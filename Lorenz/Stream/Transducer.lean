import Lorenz.Loan.Pass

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

structure Visit where
  key : String
  edit : Edit
  result : Expr

def Visit.body (v : Visit) := Block.scan (.each 0 v.key) (v.edit.send v.result)

/-- Parsed streams start their command list with `skip`. Adapted loans
enter the scan directly. Both must finish by assigning a literal flag. -/
structure Scan (f : Func) extends Visit where
  reader : String
  flag : Word
  one : f.readers = [reader]
  unique : (f.params ++ [lengthKey reader]).Nodup
  shape : f.body = .seq toVisit.body (.step (.assign "$result" (.lit flag))) ∨
    f.body = .seq (.seq .skip toVisit.body) (.step (.assign "$result" (.lit flag)))

private def visit? : (b : Block) → Option {v : Visit // b = v.body}
  | .scan (.each 0 key) (.seq b (.step (.emit item))) => do
    let ⟨e,h⟩ ← edit? b
    return ⟨⟨key,e,item⟩,by rw [← h]; rfl⟩
  | _ => none

private def loop? : (b : Block) → Option {v : Visit // b = v.body ∨ b = .seq .skip v.body}
  | .seq .skip b => do
    let ⟨v,h⟩ ← visit? b
    return ⟨v, Or.inr (by rw [h])⟩
  | b => do
    let ⟨v,h⟩ ← visit? b
    return ⟨v, Or.inl h⟩

def read? (f : Func) : Option (Scan f) := do
  match h : f.readers, b : f.body with
  | [r], .seq body (.step (.assign result (.lit flag))) =>
    if ok : result = "$result" ∧ (f.params ++ [lengthKey r]).Nodup then
      let ⟨v,shape⟩ ← loop? body
      return ⟨v,r,flag,h,ok.2,by rw [b,ok.1]; rcases shape with a|a <;> simp [a]⟩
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

theorem Scan.run (xs args : List Word) :
    f.run [xs] args =
      (Loan.Each.scan (q.edit.stepBy q.key q.result) (f.start [xs] args).env xs, q.flag) := by
  have h := q.edit.runBy q.key q.result xs (f.start [xs] args) 0
  rw [show (f.start [xs] args).output = [] from rfl,List.reverse_nil,List.nil_append] at h
  change (((q.toVisit.body.code [xs]).run sem (f.start [xs] args) 0).1.output.reverse) = _ at h
  rcases q.shape with plain|plain <;>
    simp only [Func.run,Func.pass,plain,Block.code,Block.exits,
      show q.toVisit.body.exits = false from rfl, Bool.false_or, Bool.false_eq_true,
      guardRunning,ite_false,Prog.run,Prog.thenRun,sem,Act.apply,Fold.output_write,
      Frame.env_write,ite_true] <;>
    exact congrArg (fun ws => (ws,q.flag)) h

end Lorenz.Stream.Transducer
