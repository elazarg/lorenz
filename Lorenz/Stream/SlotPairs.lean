import Lorenz.Stream.Model
import Lorenz.Loan.Alpha
import Lorenz.ScalarSize

/-!
# Corresponding stream slots

Reader accesses already use positional indices. Reader lengths, parameters
and locals share a flat frame, including the private slots of nested scans.
Take corresponding writes as a proposal. Check each read and write against
one fixed relation, including both arms of every branch and every binder.
This permits cyclic permutations and rejects inconsistent aliases without
assuming that either input came through the parser.
-/
namespace Lorenz.Stream.Identity
open Scalar Loan.Alpha

/-- One syntax walk per side and one shared budget for slot searches,
linked helper terms and all nested query comparisons. -/
def limit := 32768

private def scanKeys (s : Scan) (rest : List String) : Check (List String) := do
  match s with
  | .times _ | .rows .. => return rest
  | .each _ x => return x :: rest
  | .zip _ _ x y => return x :: y :: rest
  | .merge _ _ x y p z => p.visitTree; return x :: y :: z :: rest

/-- Charge every expanded occurrence before comparing syntax. Accumulate
keys in source order without copying a prefix at each sequence. -/
private def keys (b : Block) (rest : List String) : Check (List String) := do
  visit
  match b with
  | .skip => return rest
  | .call c => c.args.visitTrees; return c.dest :: rest
  | .step a =>
    match a with
    | .emit e | .finish e => e.visitTree; return rest
    | .assign x e => e.visitTree; return x :: rest
    | .update i old e hit => i.visitTree; e.visitTree; return old :: hit :: rest
    | .countDown x => return x :: rest
    | .advance s => scanKeys s rest
    | _ => return rest
  | .seq a b => keys a (← keys b rest)
  | .branch g a b =>
    let tail ← keys a (← keys b rest)
    match g with
    | .cond e => e.visitTree; return tail
    | .probe _ e x => e.visitTree; return x :: tail
    | .running => return tail
  | .scan s b => scanKeys s (← keys b rest)

def bindings? (b : Block) : Option (List String) := ((keys b []).run limit).map Prod.fst

private def lengths (f : Func) := f.readers.map (fun x => "len(" ++ x ++ ")")

/-- One proposal per changed slot, independent of the number of writes.
If the same slot occurs with a different partner, verification will fail.
An unmentioned name corresponds to itself unless one side is taken. -/
private def addPair (ns : Names) (p : String × String) : Check Names := do
  if p.1 == p.2 then return ns
  for (x,_) in ns do
    visit
    if x == p.1 then return ns
  return p :: ns

def propose (a b : Func) (xs ys : List String) : Check Names :=
  let left := lengths a ++ a.params ++ xs
  let right := lengths b ++ b.params ++ ys
  (left.zip right).foldlM addPair []

structure Related (ns : Names) (f g : Frame) : Prop where
  env : Matches ns f.env g.env
  sink : f.sink = g.sink
  cursors : f.cursors = g.cursors
  stopped : f.stopped = g.stopped

variable {ns : Names} {f g : Frame}

theorem Related.write (h : Related ns f g) {x y : String} (k : Ref ns x y)
    {a b : Word} (eq : a = b) : Related ns (f.write x a) (g.write y b) := by
  refine ⟨?_,h.sink,h.cursors,h.stopped⟩
  intro i j ref
  simp only [Frame.env_write,ref.alias k,eq,h.env _ _ ref]

theorem Related.move (h : Related ns f g) (cs : List (List Word × List Word)) :
    Related ns {f with cursors := cs} {g with cursors := cs} :=
  ⟨h.env,h.sink,rfl,h.stopped⟩

private def Aligned (ns : Names) (xs ys : List String) : Prop :=
  xs.length = ys.length ∧ ∀ (vs : List Word) x y, Ref ns x y →
    (xs.zip vs).lookup x = (ys.zip vs).lookup y

private def align (ns : Names) : (xs ys : List String) → Check (PLift (Aligned ns xs ys))
  | [], [] => return ⟨rfl,fun _ _ _ _ => rfl⟩
  | x::xs,y::ys => do
    let ⟨key⟩ ← lookup x y ns
    let ⟨len,rest⟩ ← align ns xs ys
    return ⟨congrArg Nat.succ len,by
      intro vs i j ref
      cases vs with
      | nil => rfl
      | cons w ws =>
        by_cases h : i = x
        · simp [h,(ref.alias key).mp h]
        · have n := mt (ref.alias key).mpr h
          simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr n,
            rest ws _ _ ref]⟩
  | _,_ => failure

/-- Frame.start zips readers and parameters independently. Equal lookup
also holds for short argument lists, duplicates, and missing inputs. -/
def start (ns : Names) (a b : Func) : Check (PLift
    (a.readers.length = b.readers.length ∧ a.params.length = b.params.length ∧
      ∀ rs args, Related ns (a.start rs args) (b.start rs args))) := do
  let ⟨count,rd⟩ ← align ns (lengths a) (lengths b)
  let ⟨arity,words⟩ ← align ns a.params b.params
  return ⟨by simpa [lengths] using count,arity,by
    intro rs args
    refine ⟨?_,rfl,rfl,rfl⟩
    intro x y h
    have len := rd (rs.map fun xs => BitVec.ofNat 32 xs.length) x y h
    simp only [lengths,List.zip_map] at len
    simp only [Func.start,Frame.start,Frame.env,List.lookup_append,words args x y h]
    exact congrArg (fun l => (((b.params.zip args).lookup y).or l).getD 0) len⟩

end Lorenz.Stream.Identity
