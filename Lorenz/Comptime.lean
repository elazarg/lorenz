import Lorenz.ScalarParse

/-!
# Metered compile-time evaluation

Each declaration computes a word using the ordinary Lorenz interpreter. A closed
expression has the same value and debit under every runtime environment.
The aggregate debit is bounded per file, including successful assertions.
Only a literal may cross from this phase to the next.
-/
namespace Lorenz.Comptime
open Scalar

def allowance : Nat := 65536

mutual
private def closed : Expr → Bool
  | .lit _ => true
  | .var _ => false
  | .unary _ x => closed x
  | .bin _ x y => closed x && closed y
  | .select c a b => closed c && closed a && closed b
  | .call _ xs => closedArgs xs

private def closedArgs : Args → Bool
  | .nil => true
  | .cons x xs => closed x && closedArgs xs
end

mutual
private theorem independent (e : Expr) (h : closed e) (s t : Env) :
    e.run s = e.run t := by
  cases e with
  | lit => rfl
  | var => contradiction
  | unary _ x => simp only [Expr.run, independent x h s t]
  | bin _ x y =>
    simp only [closed, Bool.and_eq_true] at h
    simp only [Expr.run, independent x h.1 s t, independent y h.2 s t]
  | select c a b =>
    simp only [closed, Bool.and_eq_true] at h
    simp only [Expr.run, independent c h.1.1 s t, independent a h.1.2 s t, independent b h.2 s t]
  | call _ xs => simp only [Expr.run, independentArgs xs h s t]

private theorem independentArgs (xs : Args) (h : closedArgs xs) (s t : Env) :
    xs.run s = xs.run t := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [closedArgs, Bool.and_eq_true] at h
    simp only [Args.run, independent x h.1 s t, independentArgs xs h.2 s t]
end

/-- All three literal readers used by expressions, loop counts and
resource amounts must recover exactly the original word. -/
abbrev Represents (t : String) (w : Word) : Prop :=
  word? t = some w ∧ decimal? t = some w.toNat ∧
    decimal? t (separators := true) = some w.toNat

private def render (w : Word) : Except String {t : String // Represents t w} :=
  let t := toString w.toNat
  if ok : Represents t w then .ok ⟨t,ok⟩
  else .error "inconclusive: cannot represent comptime word as a decimal literal"

/-- An unnamed stage is a checked assertion. -/
structure Stage where
  name : Option String
  expr : Expr
  value : Word
  steps : Nat
  token : {t : String // Represents t value}
  exactRun : ∀ env, expr.run env = (value, steps)
  assertion : name = none → value ≠ 0

structure File where
  entries : List Stage := []
  used : Nat := 0
  exactWork : (entries.map Stage.steps).sum = used := by rfl
  paid : used ≤ allowance := by decide

/-- The compile-time computation can be replaced by the ordinary literal
even when its actual debit differs from the static price. -/
theorem Stage.literal (s : Stage) (env : Env) :
    (Expr.lit s.value).eval env = s.expr.eval env := by
  simp only [Expr.eval, s.exactRun, Expr.run]

private def evaluate (f : File) (name : Option String) (e : Expr) : Except String File := do
  if hc : closed e then
    match run : e.runWithin (fun _ => 0) (allowance - f.used) with
    | none => throw s!"inconclusive: comptime work exceeds {allowance} steps in this file"
    | some (v,k) =>
      if ok : name = none → v ≠ 0 then
        let eq := Expr.runWithin_sound run
        let entry : Stage := ⟨name,e,v,k,← render v,fun env => (independent e hc env _).trans eq,ok⟩
        return ⟨entry :: f.entries, f.used + k, by
          simp only [List.map_cons, List.sum_cons, f.exactWork]
          exact Nat.add_comm k f.used, by
          rw [Expr.runWithin_spec, eq, limit] at run
          have := f.paid
          split at run <;> simp_all only [reduceCtorEq] <;> omega⟩
      else throw "comptime assertion failed"
  else throw "comptime expression refers to runtime state"

/-- Parse the declaration after its leading `comptime` token. Only earlier
word helpers are in scope. -/
def declaration (f : File) (words : List Helper) : Parse.Parser File := do
  let key ← Parse.name
  let test := key == "assert"
  unless test do
    if f.entries.any (·.name == some key) then throw s!"duplicate comptime name '{key}'"
    Parse.expect "="
  let e ← Parse.expression words []
  Parse.expect ";"
  let out ← evaluate f (if test then none else some key) e
  return out

/-- A single lexed reference becomes a single decimal word. Quoted paths,
ordinary binders and references to other constants are untouched. -/
def File.expand (f : File) (tail : List String) : List String :=
  match f.entries with
  | [] => tail
  | s :: _ =>
    match s.name with
    | none => tail
    | some key =>
      let token := "@" ++ key
      tail.map fun t => if t == token then s.token.val else t

theorem File.expand_length (f : File) (tail : List String) :
    (f.expand tail).length = tail.length := by
  unfold expand
  split <;> first | rfl | split <;> simp

theorem File.expand_reference (f : File) (s : Stage) (earlier : List Stage) (key : String)
    (current : f.entries = s :: earlier) (named : s.name = some key) (env : Env) :
    ∃ t, f.expand ["@" ++ key] = [t] ∧ Represents t (s.expr.eval env) := by
  refine ⟨s.token.val,?_,?_⟩
  · simp [File.expand, current, named]
  · rw [← s.literal env]
    exact s.token.property

def File.report (f : File) : String :=
  let lines := f.entries.reverse.map fun s =>
    match s.name with
    | some key => s!"@{key}={s.value.toNat} steps={s.steps}"
    | none => s!"assert passed steps={s.steps}"
  String.intercalate "\n" (lines ++ [s!"comptime steps={f.used} limit={allowance}"])

end Lorenz.Comptime
