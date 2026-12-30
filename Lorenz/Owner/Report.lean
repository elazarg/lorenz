import Lorenz.Owner.Paths
import Lorenz.Owner.Script

/-!
# Encoding an owning return

The host already holds the dense prefix. A successful invocation reports
a tag, the final capacity, the peak and refund on each axis, followed by
all initialized suffix words. A returned right arm may include writes.
An unfunded path emits nothing.
-/
namespace Lorenz.Owner
open Scalar

def grant (v : Env) : Budget :=
  ⟨(v "$fuel").toNat, (v "$space").toNat, (v "$depth").toNat⟩

inductive Tag where
  | plain | left | right

def Tag.code : Tag → Word
  | .plain => 0
  | .left => 1
  | .right => 2

def Tag.pack (t : Tag) (x : Fact.Tree) : Fact.Tree :=
  .pair (match t with
    | .plain => x
    | .left => .inl x
    | .right => .inr x) (.atom 0)

abbrev Observation := Fact.Tree × Usage

def decode (xs : List Word) : List Word → Option Observation
  | tag::cap::s::sr::c::cr::f::fr::suffix =>
    let data := xs ++ suffix
    let out := Fact.Tree.pair (.atom (cap.toNat - data.length)) (.words data)
    let u : Usage := ⟨.ofGate s.toNat sr.toNat,.ofGate c.toNat cr.toNat,.ofGate f.toNat fr.toNat⟩
    let accept := fun t : Tag =>
      if data.length ≤ cap.toNat then some (t.pack out,u) else none
    if tag = 0 then accept .plain
    else if tag = 1 then accept .left
    else if tag = 2 then accept .right
    else none
  | _ => none

/-- Distinguish a missing payload from a malformed payload. -/
def Reports (xs : List Word) (wire : Option (List Word)) (expected : Option Observation) : Prop :=
  wire.map (decode xs) = expected.map some

theorem Reports.recover {xs wire expected} (h : Reports xs wire expected) :
    wire.bind (decode xs) = expected := by
  unfold Reports at h
  cases wire <;> cases expected <;> simp_all

theorem Reports.paid {xs wire expected} (h : Reports xs wire expected) :
    wire.isSome = expected.isSome := by
  simpa [Reports] using congrArg Option.isSome h

namespace Runs

def safe (rs : Runs) := rs.all fun (w,x) => w.safe && x.safe

def emit (rs : Runs) : List (Expr × Expr) := rs.map fun (w,x) => (w.emit,x.emit)

theorem emit_ok (rs : Runs) (ok : safe rs) (v : Env) :
    (emit rs).flatMap (fun (n,x) => List.replicate (n.eval v).toNat (x.eval v)) = eval rs v := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨w,x⟩
    simp only [safe,List.all_cons,Bool.and_eq_true] at ok
    have same : x.emit.eval v = BitVec.ofNat 32 (x.eval v) := by
      simp [← Quantity.emit_ok ok.1.2 v]
    simp only [emit,List.map_cons,List.flatMap_cons,Quantity.emit_ok ok.1.1 v,same,eval]
    exact congrArg (List.append (List.replicate (w.eval v) (BitVec.ofNat 32 (x.eval v)))) (ih ok.2)

end Runs

def cmp (x y : Quantity) : Expr := .bin .le x.emit y.emit

theorem cmp_ok {x y : Quantity} (vx : x.safe) (vy : y.safe) (v : Env) :
    ((cmp x y).eval v != 0) = true ↔ x.eval v ≤ y.eval v := by
  change (Bin.le.eval (x.emit.eval v) (y.emit.eval v) != 0) = true ↔ _
  simp only [Bin.eval,flag,decide_eq_true_eq,BitVec.le_def,Quantity.emit_ok vx,Quantity.emit_ok vy]
  split <;> simp [*]

def authorize (u : Charges) (yes : Script) : Script :=
  .branch (cmp u.steps.need (.read (.var "$fuel")))
    (.branch (cmp u.cells.need (.read (.var "$space")))
      (.branch (cmp u.frames.need (.read (.var "$depth"))) yes .deny) .deny) .deny

def Charges.safe (u : Charges) : Bool :=
  (u.steps.need.safe && u.steps.give.safe) &&
    (u.cells.need.safe && u.cells.give.safe) && (u.frames.need.safe && u.frames.give.safe)

theorem authorize_ok {u : Charges} (ok : u.safe) (yes : Script) (v : Env) :
    (authorize u yes).eval v =
      if (u.eval v).Fits (grant v) then yes.eval v else none := by
  simp only [Charges.safe,Bool.and_eq_true] at ok
  have test {x : Quantity} (h : x.safe) (key : String) :
      ((cmp x (.read (.var key))).eval v != 0) = true ↔ x.eval v ≤ (v key).toNat :=
    cmp_ok (y := .read (.var key)) h rfl v
  simp only [authorize,Script.eval,test ok.1.1.1,test ok.1.2.1,test ok.2.1,Usage.Fits,grant,
    Charges.eval,Gate.eval,Demand.ofGate]
  by_cases s : u.steps.need.eval v ≤ (v "$fuel").toNat <;>
    by_cases c : u.cells.need.eval v ≤ (v "$space").toNat <;> simp [s,c]

def receipt (tag : Tag) (cap : Quantity) (u : Charges) (rs : Runs)
    (retain : Bool := false) : Script :=
  .reply [.lit (if retain then tag.code + 4 else tag.code),cap.emit,u.steps.need.emit,u.steps.give.emit,
    u.cells.need.emit,u.cells.give.emit,u.frames.need.emit,u.frames.give.emit] (Runs.emit rs)

def record (n spare : Quantity) (rs : Runs) (tag : Tag) (u : Charges)
    (retain : Bool := false) : Option Script :=
  let cap := (Runs.size n rs).add spare
  if cap.safe && u.safe && Runs.safe rs then some (authorize u (receipt tag cap u rs retain))
  else none

theorem record_ok {xs : List Word} {v : Env} {n : Quantity} (len : n.eval v = xs.length)
    (spare : Quantity) (rs : Runs) (tag : Tag) (u : Charges) {p : Script}
    (ok : record n spare rs tag u = some p) :
    Reports xs (p.eval v) (if (u.eval v).Fits (grant v) then
      some (tag.pack (.pair (.atom (spare.eval v)) (.words (xs ++ Runs.eval rs v))), u.eval v)
    else none) := by
  unfold record at ok
  dsimp only at ok
  split at ok
  · rename_i safe
    cases ok
    simp only [Bool.and_eq_true] at safe
    obtain ⟨⟨cap,paid⟩,runs⟩ := safe
    rw [authorize_ok paid]
    split
    · simp only [Charges.safe,Bool.and_eq_true] at paid
      obtain ⟨⟨⟨a,b⟩,c,d⟩,e,f⟩ := paid
      simp only [Reports,receipt,Script.eval,Runs.emit_ok rs runs,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,Option.map_some,Option.some.injEq]
      cases tag <;>
        simp only [decode,Quantity.emit_ok cap,Quantity.emit_ok a,Quantity.emit_ok b,
          Quantity.emit_ok c,Quantity.emit_ok d,Quantity.emit_ok e,Quantity.emit_ok f,
          Quantity.eval_add,Runs.size_eval,len,List.length_append,Nat.add_sub_cancel_left,
          Nat.le_add_right,ite_true]
      all_goals rfl
    · rfl
  · contradiction

end Lorenz.Owner
