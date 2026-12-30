import Lorenz.Owner.Script
import Lorenz.Plugin.Publication
import Lorenz.Stream.Append
import Lorenz.Stream.Repeat

/-!
# Compile decision trees to single-pass plugins

A leaf emits its header first. Each suffix run samples its value and
count once. The two private locals have longer names than every variable
read by any run at that leaf, even inside arguments to scalar helpers.
The result flag is written last so scripts can use every input name.
-/
namespace Lorenz.Owner.Script
open Scalar Lorenz.Stream Lorenz.Stream.Fold

mutual
private def span : Expr → Nat
  | .lit _ => 0
  | .var name => name.length
  | .unary _ e => span e
  | .bin _ x y => max (span x) (span y)
  | .select t a b => max (span t) (max (span a) (span b))
  | .call _ args => argSpan args

private def argSpan : Args → Nat
  | .nil => 0
  | .cons x xs => max (span x) (argSpan xs)
end

private def longest : List (Expr × Expr) → Nat
  | [] => 0
  | (n,x)::rest => max (max (span n) (span x)) (longest rest)

private def value (k : Nat) := "$value" ++ String.ofList (List.replicate k '$')
private def counter (k : Nat) := "$countdown" ++ String.ofList (List.replicate k '$')

private def header : List Expr → Block
  | [] => .skip
  | e::es => .seq (.step (.emit e)) (header es)

private def copies (k : Nat) (n : Expr) : Block :=
  .repeatWord (counter k) n (.seq .skip (.step (.emit (.var (value k)))))

private def runs (k : Nat) : List (Expr × Expr) → Block
  | [] => .skip
  | (n,x)::rest => .seq (.step (.assign (value k) x)) (.seq (copies k n) (runs k rest))

def body : Script → Block
  | .bind key e next => .seq (.step (.assign key e)) next.body
  | .branch test yes no => .branch (.cond test) yes.body no.body
  | .reply h suffix => .seq (header h) (.seq (runs (longest suffix) suffix)
      (.step (.assign "$result" (.lit 1))))
  | .deny => .step (.assign "$result" (.lit 0))

def provider (p : Script) (params : List String) : Func where
  name := "owner"
  target := "$out"
  readers := ["input"]
  params := params
  returnsWord := true
  body := p.body
  work := .structural _ _ _
  output := .structural _ _ _

def entry (p : Script) (params : List String) (maxInput : Nat) : Plugin.Entry where
  provider := p.provider params
  limit := maxInput
  positive := by exact Nat.zero_lt_one
  returns := rfl

def answer : Option (List Word) → List Word × Word
  | some out => (out,1)
  | none => ([],0)

private def Agree (k : Nat) (a b : Env) := ∀ key : String, key.length ≤ k → a key = b key

section
variable {k : Nat} {a b : Env}

mutual
private theorem run_eq (same : Agree k a b) (e : Expr) (h : span e ≤ k) : e.run a = e.run b := by
  cases e with
  | lit => rfl
  | var key => rw [Expr.run,Expr.run,same key h]
  | unary op x => rw [Expr.run,Expr.run,run_eq same x h]
  | bin op x y =>
    obtain ⟨hx,hy⟩ := Nat.max_le.mp h
    rw [Expr.run,Expr.run,run_eq same x hx,run_eq same y hy]
  | select t x y =>
    obtain ⟨ht,hxy⟩ := Nat.max_le.mp h
    obtain ⟨hx,hy⟩ := Nat.max_le.mp hxy
    rw [Expr.run,Expr.run,run_eq same t ht,run_eq same x hx,run_eq same y hy]
  | call f args => rw [Expr.run,Expr.run,args_eq same args h]

private theorem args_eq (same : Agree k a b) (args : Args) (h : argSpan args ≤ k) :
    args.run a = args.run b := by
  cases args with
  | nil => rfl
  | cons x rest =>
    obtain ⟨hx,hs⟩ := Nat.max_le.mp h
    rw [Args.run,Args.run,run_eq same x hx,args_eq same rest hs]
end

private theorem eval_eq (same : Agree k a b) (e : Expr) (h : span e ≤ k) : e.eval a = e.eval b :=
  congrArg Prod.fst (run_eq same e h)

end

private theorem distinct (k : Nat) : value k ≠ counter k := by
  intro h
  have eq := congrArg String.length h
  simp [value,counter] at eq
  exact (by decide : "$value".length ≠ "$countdown".length) eq

private theorem different {k : Nat} {key : String} (h : key.length ≤ k) :
    key ≠ value k ∧ key ≠ counter k := by
  have hv : k < (value k).length := by simp [value]; decide
  have hc : k < (counter k).length := by simp [counter]; decide
  exact ⟨fun eq => (Nat.not_lt_of_ge h) (eq ▸ hv),fun eq => (Nat.not_lt_of_ge h) (eq ▸ hc)⟩

private theorem header_shape (h : List Expr) :
    (header h).exits = false ∧ (header h).appends = true := by
  induction h <;> simp_all [header,Block.exits,Block.appends]

private theorem copies_shape (k : Nat) (n : Expr) :
    (copies k n).exits = false ∧ (copies k n).appends = true := by
  cases n <;> exact ⟨rfl,rfl⟩

private theorem runs_shape (k : Nat) (s : List (Expr × Expr)) :
    (runs k s).exits = false ∧ (runs k s).appends = true := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons head rest ih =>
    simp [runs,Block.exits,Block.appends,(copies_shape ..).1,(copies_shape ..).2,ih]

theorem appends (p : Script) : p.body.appends = true := by
  induction p <;> simp_all [body,Block.appends,(header_shape _).2,(runs_shape ..).2]

private theorem header_run (rs : Readers) (h : List Expr) (f : Frame) :
    let t := exec rs (header h) f
    t.env = f.env ∧ t.stopped = f.stopped ∧
      t.output.reverse = f.output.reverse ++ h.map (fun e => e.eval f.env) := by
  induction h generalizing f with
  | nil => simp [header,exec_skip]
  | cons e es ih =>
    let g := {f with sink := f.sink.push (e.eval f.env)}
    change (exec rs (header es) g).env = _ ∧ (exec rs (header es) g).stopped = _ ∧
      (exec rs (header es) g).output.reverse = _
    obtain ⟨vars,live,out⟩ := ih g
    refine ⟨vars,live,?_⟩
    rw [out]
    simp [g,output_push,env_mk]

private theorem runs_run (rs : Readers) (s : List (Expr × Expr)) (k : Nat) (env : Env)
    (f : Frame) (live : f.stopped = false) (same : Agree k f.env env) (fresh : longest s ≤ k) :
    (exec rs (runs k s) f).output.reverse = f.output.reverse ++
      s.flatMap (fun (n,x) => List.replicate (n.eval env).toNat (x.eval env)) := by
  induction s generalizing f with
  | nil => simp [runs,exec_skip]
  | cons pair rest ih =>
    obtain ⟨n,x⟩ := pair
    obtain ⟨pairFresh,tailFresh⟩ := Nat.max_le.mp fresh
    obtain ⟨hn,hx⟩ := Nat.max_le.mp pairFresh
    let g := f.write (value k) (x.eval f.env)
    let t := exec rs (copies k n) g
    have temp : Agree k g.env env := by
      intro key short
      simp only [g,Frame.env_write,ite_eq_right (different short).1,same key short]
    obtain ⟨out,kept,_,active⟩ := repeat_emit rs g n (counter k) (value k) (distinct k) live
    change t.output = List.replicate (n.eval g.env).toNat (g.env (value k)) ++ g.output at out
    rw [eval_eq temp n hn,show g.env (value k) = x.eval env by
      simp [g,Frame.env_write,eval_eq same x hx]] at out
    have next : Agree k t.env env :=
      fun key short => (kept key (different short).2).trans (temp key short)
    simp only [runs,exec_seq,Block.exits,(copies_shape ..).1,Bool.false_and,
      Bool.false_eq_true,ite_false,exec_step,Act.apply]
    rw [ih t active next tailFresh,out]
    simp [g,output_write]

/-- The script appends a successful reply to any existing output.
Failure clears the validity flag, leaving earlier output unpublished. -/
theorem append (rs : Readers) (p : Script) (f : Frame)
    (live : f.stopped = false) :
    let t := exec rs p.body f
    let reply := answer (p.eval f.env)
    (t.output.reverse,t.env "$result") = (f.output.reverse ++ reply.1,reply.2) := by
  induction p generalizing f with
  | deny =>
    change ((f.write "$result" 0).output.reverse,(f.write "$result" 0).env "$result") = _
    simp [output_write,Frame.env_write,eval,answer]
  | bind key e next ih =>
    let g := f.write key (e.eval f.env)
    have vars : g.env = put f.env key (e.eval f.env) :=
      funext (fun x => f.env_write key x _)
    simp only [body,exec_seq,Block.exits,Bool.false_and,Bool.false_eq_true,ite_false,exec_step,
      Act.apply,eval]
    exact (ih g live).trans (by rw [vars]; rfl)
  | branch test yes no l r =>
    simp only [body,exec_if,eval]
    split
    · exact l f live
    · exact r f live
  | reply h suffix =>
    let g := exec rs (header h) f
    let t := exec rs (runs (longest suffix) suffix) g
    obtain ⟨vars,active,out⟩ := header_run rs h f
    have same : Agree (longest suffix) g.env f.env := fun key _ => congrFun vars key
    have words := runs_run rs suffix _ f.env g (active.trans live) same (Nat.le_refl _)
    simp only [body,exec_seq,(header_shape _).1,(runs_shape ..).1,Bool.false_and,
      Bool.false_eq_true,ite_false,exec_step,Act.apply,Frame.env_write,output_write,ite_true]
    change (t.output.reverse,(1 : Word)) = _
    rw [words]
    simp [g,out,eval,answer]

/-- The generated stream never emits a partial reply. A rejected
operation leaves both an empty output and a zero validity flag. -/
theorem run (p : Script) (params : List String) (maxInput : Nat) (xs args : List Word) :
    (p.entry params maxInput).provider.run [xs] args =
      answer (p.eval (Frame.start ["input"] params [xs] args).env) :=
  append [xs] p (Frame.start ["input"] params [xs] args) rfl

theorem offer (p : Script) (params : List String) (maxInput : Nat) (xs args : List Word) :
    (p.entry params maxInput).offer [xs] args =
      p.eval (Frame.start ["input"] params [xs] args).env := by
  unfold Plugin.Entry.offer
  rw [run]
  cases p.eval (Frame.start ["input"] params [xs] args).env <;> rfl

theorem peak (p : Script) (params : List String) (maxInput : Nat) (xs args : List Word) :
    ((p.entry params maxInput).provider.pass [xs] args).1.sink.high =
      ((p.eval (Frame.start ["input"] params [xs] args).env).getD []).length := by
  rw [Func.peak_eq _ _ _ p.appends,run]
  cases p.eval (Frame.start ["input"] params [xs] args).env <;> rfl

/-- All traversals count down from a word with a static bound. Neither
the work ceiling nor the scratch reservation grows with the input. -/
private theorem fixed (p : Script) (steps : Bool) (n : Nat) :
    (p.body.bound steps).eval n = (p.body.bound steps).eval 0 := by
  have first (h : List Expr) : ((header h).bound steps).eval n =
      ((header h).bound steps).eval 0 := by
    induction h <;> simp_all [header,Block.bound,Formula.lit,Stream.Formula.eval]
  have one (k : Nat) (e : Expr) : ((copies k e).bound steps).eval n =
      ((copies k e).bound steps).eval 0 := by
    cases e <;> simp [copies,Block.repeatWord,Block.bound,Scan.bound,Formula.lit,Stream.Formula.eval]
  have more (k : Nat) (s : List (Expr × Expr)) : ((runs k s).bound steps).eval n =
      ((runs k s).bound steps).eval 0 := by
    induction s <;> simp_all [runs,Block.bound,Formula.lit,Stream.Formula.eval]
  induction p <;> simp_all [body,Block.bound,Formula.lit,Stream.Formula.eval]

def work (p : Script) := (p.body.bound true).eval 0
def width (p : Script) := (p.body.bound false).eval 0

theorem quote (p : Script) (params : List String) (maxInput n : Nat) :
    (p.entry params maxInput).quote [n] = ⟨p.work + 4,n + p.width,1⟩ := by
  rw [Plugin.Entry.quote_singleton]
  change Budget.mk ((p.body.bound true).bound.eval n + 4)
    (n + (p.body.bound false).bound.eval n) 1 = _
  rw [Formula.bound_eval,Formula.bound_eval,fixed,fixed p false]
  rfl

theorem admitted (p : Script) (params : List String) (maxInput n : Nat) (b : Budget) :
    (p.entry params maxInput).admitted [n] b = true ↔
      n ≤ maxInput ∧ p.work + 4 ≤ b.steps ∧ n + p.width ≤ b.cells ∧ 1 ≤ b.frames := by
  rw [Plugin.Entry.admitted,quote]
  by_cases h : n ≤ maxInput <;> simp [entry,Plugin.Within,Plugin.span,h]

end Lorenz.Owner.Script
