import Lorenz.Stream.Event

/-!
# Recognize a register computation under an admission gate

Recover the visit from the final stream after all client edits. Prices
and argument names may have changed. Recognizing the actual body lets
the same test cover an adapted mutable loan and a hand-written stream.
-/
namespace Lorenz.Stream.Transducer
open Scalar
open Loan (Edit)

private def edit? : (b : Block) → Option {e : Edit // e.stream = b}
  | .skip => some ⟨.skip,rfl⟩
  | .step (.assign key e) => some ⟨.assign key e,rfl⟩
  | .seq a b => do
    let ⟨x,h⟩ ← edit? a
    let ⟨y,k⟩ ← edit? b
    return ⟨.seq x y, by rw [Edit.stream,h,k]⟩
  | .branch (.cond e) a b => do
    let ⟨x,h⟩ ← edit? a
    let ⟨y,k⟩ ← edit? b
    return ⟨.branch e x y, by rw [Edit.stream,h,k]⟩
  | _ => none

private def lengthKey (r : String) := "len(" ++ r ++ ")"

structure Loop where
  init : Edit
  key : String
  body : Block
  visit : Event.Visit body

def Loop.code (p : Loop) := Block.seq p.init.stream (.scan (.each 0 p.key) p.body)

structure Scan (f : Func) extends Loop where
  reader : String
  result : Expr
  one : f.readers = [reader]
  unique : (f.params ++ [lengthKey reader]).Nodup
  shape : ∀ rs s, Fold.exec rs f.body s =
    Fold.exec rs (.seq toLoop.code (.step (.assign "$result" result))) s

private def loop? : (b : Block) → Option {p : Loop //
    ∀ rs s, Fold.exec rs b s = Fold.exec rs p.code s}
  | .seq init (.scan (.each 0 key) body) => do
    let ⟨e,h⟩ ← edit? init
    let v ← Event.read? body
    return ⟨⟨e,key,body,v⟩,by rw [← h]; intros; rfl⟩
  | .scan (.each 0 key) body => do
    let v ← Event.read? body
    return ⟨⟨.skip,key,body,v⟩,by
      intro rs s
      simp [Loop.code,Edit.stream,Fold.exec_seq,Fold.exec_skip,Block.exits]⟩
  | _ => none

def read? (f : Func) : Option (Scan f) := do
  match h : f.readers, b : f.body with
  | [r], .seq body (.step (.assign name result)) =>
    if ok : name = "$result" ∧ (f.params ++ [lengthKey r]).Nodup ∧ body.exits = false then
      let ⟨v,shape⟩ ← loop? body
      return ⟨v,r,result,h,ok.2.1,by
        intro rs s
        simp only [b,ok.1,Fold.exec_seq,ok.2.2,shape,Loop.code,Block.exits,Edit.noBreak,
          Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false]⟩
    else none
  | _, _ => none

private theorem readback (names : List String) (ws : List Word)
    (n : names.length = ws.length) (u : names.Nodup) :
    names.map (fun x => ((names.zip ws).lookup x).getD (0 : Word)) = ws := by
  induction names generalizing ws with
  | nil => cases ws <;> simp_all
  | cons a names ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [List.nodup_cons] at u
      rw [List.map_cons,List.zip_cons_cons,List.cons.injEq]
      refine ⟨by simp,Eq.trans ?_ (ih ws (by simpa using n) u.2)⟩
      apply List.map_congr_left
      intro x hx
      have ne : x ≠ a := fun h => u.1 (h ▸ hx)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]

variable {f : Func} (q : Scan f)

def Scan.keys := f.params ++ [lengthKey q.reader]

theorem Scan.start (xs args : List Word) (arity : args.length = f.params.length) :
    q.keys.map (f.start [xs] args).env = args ++ [BitVec.ofNat 32 xs.length] := by
  have h := readback q.keys (args ++ [BitVec.ofNat 32 xs.length])
    (by simp [keys,arity]) q.unique
  unfold keys at h
  rw [List.zip_append arity.symm] at h
  rw [Func.start,q.one]
  exact h

private def assigned : Edit → List String → List String
  | .skip, ks => ks
  | .assign x _, ks => x :: ks
  | .seq a b, ks | .branch _ a b, ks => assigned a (assigned b ks)

/-- Compare all pre-loop registers. Locals introduced inside a visit
must be bound before use and need no correspondence on the next item. -/
def Scan.carried := (q.keys ++ assigned q.init []).eraseDups

def Scan.eval (xs : List Word) (e : Env) :=
  let z := xs.foldl (q.visit.step q.key) (q.init.apply e,[])
  (z.2.reverse,q.result.eval z.1)

theorem Scan.run (xs args : List Word) :
    f.run [xs] args = q.eval xs (f.start [xs] args).env := by
  let s := f.start [xs] args
  let first := Fold.exec [xs] q.init.stream s
  let scan := Block.scan (.each 0 q.key) q.body
  have ⟨env,out,_⟩ := q.init.stream_apply [xs] s 0
  have traced := q.visit.scan xs q.key first
  change first.env = _ at env
  change first.output = [] at out
  rw [env,out] at traced
  let z := Fold.exec [xs] f.body s
  change (z.output.reverse,z.env "$result") = _
  simp only [z,q.shape,Loop.code,Fold.exec_seq,Fold.exec_step,Block.exits,Edit.noBreak,
    Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false,Act.apply,Fold.output_write,
    Frame.env_write,ite_true]
  exact congrArg (fun p : Event.State => (p.2.reverse,q.result.eval p.1)) traced

end Lorenz.Stream.Transducer
