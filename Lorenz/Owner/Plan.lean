import Lorenz.Store
import Lorenz.ScalarExpr
import Lorenz.Loan.Program

/-!
# Projection of an owning procedure

Products and sums retain the exact layout of the typed program. An
array exposes its spare capacity and initialized prefix, a ticket adds
its pending width. Opaque edits enter the projection only through a
witness for a whole operation such as filling a ticket.
-/
namespace Lorenz.Owner
open Static Store Fact

inductive Plan where
  | skip
  | tick (n : Nat)
  | seq (x y : Plan)
  | first (x : Plan)
  | swap
  | unit
  | ununit
  | assoc
  | dist
  | inl
  | inr
  | branch (x y : Plan)
  | call (x : Plan)
  | rotate
  | erase
  | replace
  | guard
  | word (xs : List (String × Kind)) (e : Scalar.Expr)
  | save (x : Word)
  | release
  | reserve (n : Nat)
  | request (limit : Nat)
  | fill
  | cancel
  | push
  | snapshot
  | scan (f : Loan.Func) (rest : List (String × Kind)) (key : String) (args : Scalar.Args)
  deriving Repr

namespace Plan

def env : List (String × Kind) → Tree → Scalar.Env
  | (key,k)::xs, .pair a b =>
    let v := env xs b
    match k with
    | .word | .saved => Scalar.put v key (BitVec.ofNat 32 (a.get []))
    | .buffer =>
      let withLen := Scalar.put v s!"len({key})" (BitVec.ofNat 32 (a.get [.snd]))
      Scalar.put withLen s!"{key}.spare" (BitVec.ofNat 32 (a.get [.fst]))
    | .pending => Scalar.put v s!"{key}.width" (BitVec.ofNat 32 (a.get [.fst]))
    | .quota _ => Scalar.put v s!"{key}.balance" (BitVec.ofNat 32 (a.get []))
    | _ => v
  | _, _ => fun _ => 0

/-- A literal issue returns a sum in place. A checked dynamic request
also distributes the continuation's context over the two alternatives. -/
def reserveAt (spare : Nat) (xs : List Word) (w s : Nat) (pack : Tree → Tree) : Tree × Usage :=
  let old := Tree.pair (.atom spare) (.words xs)
  if w ≤ spare then
    (.inl (pack (.pair (.atom w) old)), .tick (2+w))
  else
    let n := xs.length
    let cap := n + spare
    let c := max (n+w) (2*cap)
    let draw := 2+w+n
    if c ≤ s then
      (.inl (pack (.pair (.atom w) (.pair (.atom (c-n)) (.words xs)))),
        ⟨.ofGate draw 0, .ofGate c cap, .zero⟩)
    else
      (.inr (pack old), ⟨.ofGate draw (w+n), .zero, .zero⟩)

def eval : Plan → Tree → Nat → Option (Tree × Usage)
  | .skip, a, _ => some (a,.zero)
  | .tick n, a, _ => some (a,.tick n)
  | .seq x y, a, s => do
    let (b,u) ← x.eval a s
    let (c,v) ← y.eval b (u.cells.remaining s)
    return (c,u.seq v)
  | .first x, .pair a b, s => do
    let (c,u) ← x.eval a s
    return (.pair c b,u)
  | .swap, .pair a b, _ => some (.pair b a,.zero)
  | .unit, a, _ => some (.pair a (.atom 0),.zero)
  | .ununit, .pair a _, _ => some (a,.zero)
  | .assoc, .pair (.pair a b) c, _ => some (.pair a (.pair b c),.zero)
  | .dist, .pair (.inl a) c, _ => some (.inl (.pair a c),.zero)
  | .dist, .pair (.inr b) c, _ => some (.inr (.pair b c),.zero)
  | .inl, a, _ => some (.inl a,.zero)
  | .inr, a, _ => some (.inr a,.zero)
  | .branch x _, .inl a, s => x.eval a s
  | .branch _ y, .inr b, s => y.eval b s
  | .call x, a, s => do
    let (b,u) ← x.eval a s
    return (b,u.invoke)
  | .rotate, .pair a (.pair b c), _ => some (.pair b (.pair a c),.zero)
  | .erase, .pair _ b, _ => some (b,.zero)
  | .replace, .pair a _, _ => some (a,.zero)
  | .guard, .pair (.atom w) a, _ => some (if w = 0 then .inr a else .inl a,.tick 1)
  | .word xs e, a, _ =>
    let r := e.run (env xs a)
    some (.pair (.atom r.1.toNat) a,.tick r.2)
  | .save x, .atom 0, _ => some (.atom x.toNat,allocate)
  | .release, .atom _, _ => some (.atom 0,Store.release 1)
  | .reserve n, .pair (.atom spare) (.words xs), s => some (reserveAt spare xs n s id)
  | .request limit, .pair (.atom w) (.pair (.pair (.atom spare) (.words xs)) t), s =>
    if w ≤ limit then some (reserveAt spare xs w s (fun a => .pair a t))
    else some (.inr (.pair (.pair (.atom spare) (.words xs)) t),.zero)
  | .fill, .pair (.pair (.atom w) (.pair (.atom spare) (.words xs))) (.atom v), _ =>
    some (.pair (.atom (spare-w)) (.words (xs ++ List.replicate w (BitVec.ofNat 32 v))),.zero)
  | .cancel, .pair (.atom w) buf, _ => some (buf,⟨.ofGate 0 w,.zero,.zero⟩)
  | .push, .pair (.pair (.atom spare) (.words xs)) (.atom v), _ =>
    let out := Tree.words (xs ++ [BitVec.ofNat 32 v])
    if 0 < spare then some (.pair (.atom (spare-1)) out,.tick 1)
    else
      let n := xs.length
      let c := max 1 (2*n)
      some (.pair (.atom (c-(n+1))) out,⟨.ofGate (2+n) 0,.ofGate c n,.zero⟩)
  | .snapshot, .pair (.atom spare) (.words xs), _ =>
    some (.pair (.pair (.atom spare) (.words xs)) (.atom (BitVec.ofNat 32 spare).toNat),.zero)
  | .scan f rest key args, .pair (.pair (.atom spare) (.words xs)) t, _ =>
    let v := Scalar.put (env rest t) s!"len({key})" (BitVec.ofNat 32 xs.length)
    let ws := (args.run v).1
    let out := f.run xs [] ws
    let u := Usage.tick (f.execute xs [] ws).2.steps.peak
    some (.pair (.atom out.2.toNat) (.pair (.pair (.atom spare) (.words out.1)) t),
      (Usage.tick args.cost).seq u.invoke)
  | _, _, _ => none

end Plan

/-- This is evidence for the original binding at every input and allowance,
including paths that fail admission. -/
structure Witness {α β : Type} (i : Account α) (j : Account β) (code : Prog Op α β) where
  plan : Plan
  sound : ∀ x s, plan.eval (i.view x) s =
    let r := code.run sem x s
    some (j.view r.1, r.2)

end Lorenz.Owner
