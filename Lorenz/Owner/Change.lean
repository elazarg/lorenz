import Lorenz.Owner.Retry
import Lorenz.Owner.Apply
import Lorenz.Loan.Compare

/-!
# Pick the implementation against an all-length budget

A cheaper loop can make the setup more expensive. The optimizer must
show coverage of the reference procedure's transport grants, including
at zero length. Fall back to charging in the loop if the check fails.
-/
namespace Lorenz.Owner
open Scalar Loan.Measured

inductive Change where
  | direct (b : Stream.Block)
  | speculative (pass post : Stream.Block)

def Change.body : Change → Stream.Block
  | .direct b => b
  | .speculative a b => .seq a b

def Change.retains : Change → Bool
  | .direct _ => false
  | .speculative .. => true

def footer (retain : Bool) (xs : List Scalar.Word) :=
  if retain then readChoice xs else readFooter

def Change.width (readers params : List String) (c : Change) :
    Stream.Width readers params c.body :=
  match c with
  | .direct b => .structural _ _ b
  | .speculative a b => Stream.checkpointWidth readers params a b

def Paths.change (n : Quantity) (prior : Charges) (paths : Paths) (lift : Bool) : Option Change :=
  match paths.route n prior with
  | some b => some (.direct b)
  | none => (paths.retry n prior lift).map (fun (a,b) => .speculative a b)

theorem Paths.change_ok {xs : List Scalar.Word} {s : Stream.Frame} {n : Quantity}
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = []) (mark : s.sink.mark = 0)
    (paths : Paths) (prior : Charges) {c : Change} {lift : Bool}
    (ok : paths.change n prior lift = some c) :
    Routed xs s prior paths c.body (footer c.retains xs) := by
  unfold change at ok
  split at ok
  · rename_i h
    cases ok
    exact paths.route_ok len empty input live start prior h
  · obtain ⟨⟨a,b⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact paths.retry_ok len empty input live start mark prior h

def versions (p : Plan) (keys : List String) (limit : Nat) (o : Origin) : Bool → Option Change :=
  let n := size limit
  let prior := o.charge n
  (p.paths n (initial keys o) (available prior)).prune.change n prior

def transform (b : Change) (keys : List String) (limit : Nat) : Plugin.Entry where
  provider := {
    name := "owner"
    target := "$out"
    readers := ["input"]
    params := params keys
    returnsWord := true
    body := b.body
    work := .structural _ _ _
    output := Change.width _ _ b }
  limit := limit
  positive := Nat.zero_lt_one
  returns := rfl

def Change.affordable (base alt : Change) (keys : List String) (limit : Nat) : Bool :=
  let a := (transform base keys limit).provider
  let b := (transform alt keys limit).provider
  b.work.bill.fits a.work.bill && b.output.bill.fits a.output.bill

theorem Change.affordable_ok {base alt : Change} {keys : List String} {limit : Nat}
    (h : base.affordable alt keys limit) (n : Nat) :
    ((transform base keys limit).quote [n]).Covers ((transform alt keys limit).quote [n]) := by
  obtain ⟨s,w⟩ := Bool.and_eq_true_iff.mp h
  rw [Plugin.Entry.quote_singleton,Plugin.Entry.quote_singleton]
  exact ⟨Nat.add_le_add_right (Loan.Bound.fits_sound s n) _,
    Nat.add_le_add_left (Loan.Bound.fits_sound w n) _, Nat.le_refl _⟩

namespace Change

def choose (keys : List String) (limit : Nat) (make : Bool → Option Change) : Option Change :=
  match make false with
  | none => none
  | some base =>
    if base.retains then
      match make true with
      | some alt => if base.affordable alt keys limit then some alt else some base
      | none => some base
    else some base

variable {make : Bool → Option Change} {keys : List String} {limit : Nat} {b : Change}
    (chosen : choose keys limit make = some b)
include chosen

theorem selected : ∃ lift, make lift = some b := by
  unfold choose at chosen
  split at chosen
  · contradiction
  rename_i base h
  split at chosen
  · split at chosen
    · rename_i alt made
      split at chosen
      · exact ⟨true,made.trans chosen⟩
      · exact ⟨false,h.trans chosen⟩
    · exact ⟨false,h.trans chosen⟩
  · exact ⟨false,h.trans chosen⟩

theorem quote {base : Change} (ref : make false = some base) (n : Nat) :
    ((transform base keys limit).quote [n]).Covers ((transform b keys limit).quote [n]) := by
  unfold choose at chosen
  rw [ref] at chosen
  simp only at chosen
  split at chosen
  · split at chosen
    · split at chosen
      · rename_i ok
        cases chosen
        exact Change.affordable_ok ok n
      · cases chosen; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    · cases chosen; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  · cases chosen; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem admitted {base : Change} (ref : make false = some base)
    (n : Nat) (grant : Budget) (paid : (transform base keys limit).admitted [n] grant) :
    (transform b keys limit).admitted [n] grant := by
  obtain ⟨steps,cells,frames⟩ := quote chosen ref n
  unfold Plugin.Entry.admitted at paid ⊢
  split at paid
  · rename_i within
    rw [ite_eq_left (show Plugin.Within [n] (transform b keys limit).limit
      (transform b keys limit).caps from within)]
    simp only [decide_eq_true_eq] at paid ⊢
    exact ⟨Nat.le_trans steps paid.1,Nat.le_trans cells paid.2.1,
      Nat.le_trans frames paid.2.2⟩
  · contradiction

end Change

def changes (p : Plan) (keys : List String) (limit : Nat) (o : Origin) : Option Change :=
  Change.choose (o.keys keys) limit (versions p keys limit o)

variable {p : Plan} {keys : List String} {limit : Nat} {b : Change} {o : Origin}
    (chosen : changes p keys limit o = some b)
include chosen

theorem changes_selected : ∃ lift, versions p keys limit o lift = some b :=
  Change.selected chosen

theorem changes_quote {base : Change} (ref : versions p keys limit o false = some base) (n : Nat) :
    ((transform base (o.keys keys) limit).quote [n]).Covers ((transform b (o.keys keys) limit).quote [n]) :=
  Change.quote chosen ref n

theorem changes_admitted {base : Change} (ref : versions p keys limit o false = some base)
    (n : Nat) (grant : Budget) (paid : (transform base (o.keys keys) limit).admitted [n] grant) :
    (transform b (o.keys keys) limit).admitted [n] grant :=
  Change.admitted chosen ref n grant paid

end Lorenz.Owner
