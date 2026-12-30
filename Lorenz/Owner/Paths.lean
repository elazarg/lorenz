import Lorenz.Owner.Emission
import Lorenz.Owner.Charges

/-!
# Partial evaluation over symbolic owners and grants

A leaf holds a layout and the charges of one source path. A fork
depends on words or the amount of available storage. Missing evidence
is a compile-time failure. A source denial is decided later from a
complete leaf and the three grants.
-/
namespace Lorenz.Owner
open Scalar

structure Leaf where
  out : Symbol
  cost : Charges

def Leaf.eval (xs : List Word) (v : Env) (μ : Rewrite) (a : Leaf) : Fact.Tree × Usage :=
  (a.out.eval xs v μ, a.cost.eval v)

inductive Paths where
  | done (out : Symbol) (cost : Charges)
  | fork (x y : Quantity) (yes no : Paths)
  | observe (q : Scan) (next : Paths)
  | measure (q : Emission) (next : Paths)
  | unsupported

namespace Paths

def pick (v : Env) (xs : List Word) (μ : Rewrite) : Paths → Option Leaf
  | .done a u => some ⟨a,u⟩
  | .fork x y yes no => if x.eval v ≤ y.eval v then pick v xs μ yes else pick v xs μ no
  | .measure q k => if q.Agrees xs v μ then pick v xs μ k else none
  | .observe q k => if q.Agrees xs v μ then pick v xs μ k else none
  | .unsupported => none

/-- Eliminate choices known before deployment. -/
def choose : Quantity → Quantity → Paths → Paths → Paths
  | .lit x, .lit y, yes, no => if x ≤ y then yes else no
  | .lit 0, _, yes, _ => yes
  | x, y, yes, no => .fork x y yes no

@[simp] theorem pick_choose (v : Env) (xs : List Word) (μ : Rewrite) (x y : Quantity) (yes no : Paths) :
    (choose x y yes no).pick v xs μ = if x.eval v ≤ y.eval v then yes.pick v xs μ else no.pick v xs μ := by
  unfold choose
  split <;> simp [pick]
  split <;> rename_i h <;> simp [h]

def follow (next : Symbol → Charges → Paths) : Paths → Paths
  | .done a u => next a u
  | .fork x y yes no => .fork x y (follow next yes) (follow next no)
  | .measure q k => .measure q (follow next k)
  | .observe q k => .observe q (follow next k)
  | .unsupported => .unsupported

@[simp] theorem pick_follow (v : Env) (xs : List Word) (μ : Rewrite) (p : Paths) (k : Symbol → Charges → Paths) :
    (follow k p).pick v xs μ =
      (p.pick v xs μ).bind (fun a => (k a.out a.cost).pick v xs μ) := by
  induction p with
  | done | unsupported => rfl
  | observe q k ih | measure q k ih =>
    simp only [follow,pick,ih]
    split <;> rfl
  | fork x y yes no ih jh =>
    simp only [follow,pick,ih,jh]
    split <;> rfl

def reserve (n spare w : Quantity) (runs : Runs) (s : Space) (pack : Symbol → Symbol) : Paths :=
  let old := Symbol.pair (.atom spare) (.words runs)
  let len := Runs.size n runs
  let cap := len.add spare
  let c := (len.add w).max (cap.add cap)
  let draw := ((Quantity.lit 2).add w).add len
  choose w spare
    (.done (.inl (pack (.pair (.atom w) old))) (.tick ((Quantity.lit 2).add w)))
    (choose (s.threshold c) s.grant
      (.done (.inl (pack (.pair (.atom w) (.pair (.atom (c.sub len)) (.words runs)))))
        ⟨⟨draw,.lit 0⟩,⟨c,cap⟩,.zero⟩)
      (.done (.inr (pack old)) ⟨⟨draw,w.add len⟩,.zero,.zero⟩))

def push (n spare x : Quantity) (rs : Runs) : Paths :=
  let out := Symbol.words (rs ++ [(.lit 1,x)])
  let len := Runs.size n rs
  let c := (Quantity.lit 1).max (len.add len)
  choose (.lit 1) spare
    (.done (.pair (.atom (spare.sub (.lit 1))) out) (.tick (.lit 1)))
    (.done (.pair (.atom (c.sub (len.add (.lit 1)))) out)
      ⟨⟨(Quantity.lit 2).add len,.lit 0⟩,⟨c,len⟩,.zero⟩)

/-- A fresh stream destination has no spare capacity. The source pays
once to plan, then again to write only if the reservation succeeds. -/
def produce (q : Emission) (rest : Symbol) (argsCost limit : Nat) (s : Space) : Paths :=
  let old := Symbol.pair (.pair (.atom (.lit 0)) .empty) rest
  let out := Symbol.pair (.atom Emission.value) (.pair (.pair (.atom (.lit 0)) .emitted) rest)
  let pass := (Charges.tick (.lit argsCost)).seq (.tick q.steps)
  let draw := (Quantity.lit 2).add q.width
  let reserve : Charges := ⟨⟨draw,.lit 0⟩,⟨q.width,.lit 0⟩,.zero⟩
  let decline : Charges := ⟨⟨draw,q.width⟩,.zero,.zero⟩
  choose q.width (.lit limit)
    (choose (s.threshold q.width) s.grant
      (.done (.inl out) (pass.seq (reserve.seq pass)).invoke)
      (.done (.inr old) (pass.seq decline).invoke))
    (.done (.inr old) pass.invoke)

/-- The destination prefix stays with the caller. A resize needs space
for the new allocation before refunding the old capacity. -/
def extend (q : Emission) (d spare : Quantity) (rest : Symbol) (argsCost limit : Nat)
    (s : Space) : Paths :=
  let pass := (Charges.tick (.lit argsCost)).seq (.tick q.steps)
  let decline := fun (charge : Charges) =>
    let old := Symbol.pair (.pair (.atom spare) (.retained d false)) rest
    Paths.done (.inr old) charge.invoke
  let accept := fun (remaining : Quantity) (charge : Charges) =>
    let buf := Symbol.pair (.atom remaining) (.retained d true)
    let out := Symbol.pair (.atom Emission.value) (.pair buf rest)
    Paths.done (.inl out) (pass.seq (charge.seq pass)).invoke
  let cap := d.add spare
  let size := d.add q.width
  let c := size.max (cap.add cap)
  let draw := (Quantity.lit 2).add q.width
  choose q.width (.lit limit)
    (choose q.width spare
      (accept (spare.sub q.width) (.tick draw))
      (choose (s.threshold c) s.grant
        (accept (c.sub size) ⟨⟨draw.add d,.lit 0⟩,⟨c,cap⟩,.zero⟩)
        (decline (pass.seq ⟨⟨draw.add d,q.width.add d⟩,.zero,.zero⟩))))
    (decline pass)

end Paths

def scalar : Expr → Quantity
  | .lit w => .lit w.toNat
  | e => .read e

@[simp] theorem scalar_eval (e : Expr) (v : Env) :
    (scalar e).eval v = (e.eval v).toNat := by
  cases e <;> rfl

def Plan.paths (n : Quantity) : Plan → Symbol → Space → Paths
  | .skip, a, _ => .done a .zero
  | .tick k, a, _ => .done a (.tick (.lit k))
  | .seq p q, a, s =>
    (p.paths n a s).follow fun b u =>
      (q.paths n b (s.after u.cells)).follow fun c w => .done c (u.seq w)
  | .first x, .pair a b, s => (x.paths n a s).follow fun c u => .done (.pair c b) u
  | .swap, .pair a b, _ => .done (.pair b a) .zero
  | .unit, a, _ => .done (.pair a (.atom (.lit 0))) .zero
  | .ununit, .pair a _, _ => .done a .zero
  | .assoc, .pair (.pair a b) c, _ => .done (.pair a (.pair b c)) .zero
  | .dist, .pair (.inl a) c, _ => .done (.inl (.pair a c)) .zero
  | .dist, .pair (.inr b) c, _ => .done (.inr (.pair b c)) .zero
  | .inl, a, _ => .done (.inl a) .zero
  | .inr, a, _ => .done (.inr a) .zero
  | .branch x _, .inl a, s => x.paths n a s
  | .branch _ y, .inr b, s => y.paths n b s
  | .call p, a, s => (p.paths n a s).follow fun b u => .done b u.invoke
  | .rotate, .pair a (.pair b c), _ => .done (.pair b (.pair a c)) .zero
  | .erase, .pair _ b, _ => .done b .zero
  | .replace, .pair a _, _ => .done a .zero
  | .guard, .pair (.atom w) a, _ =>
    .choose w (.lit 0) (.done (.inr a) (.tick (.lit 1))) (.done (.inl a) (.tick (.lit 1)))
  | .word fs e, a, _ =>
    match Symbol.substitute (Symbol.names n fs a) e with
    | some r => .done (.pair (.atom (scalar r)) a) (.tick (.lit e.cost))
    | none => .unsupported
  | .save x, .atom (.lit 0), _ => .done (.atom (.lit x.toNat))
      ⟨⟨.lit 1,.lit 0⟩,⟨.lit 1,.lit 0⟩,.zero⟩
  | .release, .atom _, _ => .done (.atom (.lit 0))
      ⟨⟨.lit 1,.lit 0⟩,⟨.lit 0,.lit 1⟩,.zero⟩
  | .reserve k, .pair (.atom spare) (.words rs), s => .reserve n spare (.lit k) rs s id
  | .request k, .pair (.atom w) (.pair (.pair (.atom spare) (.words rs)) t), s =>
    .choose w (.lit k)
      (.reserve n spare (w.cap k) rs s (fun a => .pair a t))
      (.done (.inr (.pair (.pair (.atom spare) (.words rs)) t)) .zero)
  | .fill, .pair (.pair (.atom w) (.pair (.atom spare) (.words rs))) (.atom x), _ =>
    .done (.pair (.atom (spare.sub w)) (.words (rs ++ [(w,x)]))) .zero
  | .cancel, .pair (.atom w) buf, _ => .done buf ⟨⟨.lit 0,w⟩,.zero,.zero⟩
  | .push, .pair (.pair (.atom spare) (.words rs)) (.atom x), _ => .push n spare x rs
  | .snapshot, .pair (.atom spare) (.words rs), _ =>
    if spare.safe then
      .done (.pair (.pair (.atom spare) (.words rs)) (.atom (.read spare.emit))) .zero
    else .unsupported
  | .scan f fs key args, .pair (.pair (.atom spare) (.words rs)) a, _ =>
    match Scan.prepare n fs key args rs a f with
    | none => .unsupported
    | some q =>
      let out := Symbol.pair (.atom (.lit 0)) (.pair (.pair (.atom spare) (.changed q.tail)) a)
      let call := (Charges.tick q.steps).invoke
      .observe q (.done out ((Charges.tick (.lit args.cost)).seq call))
  | .newBuffer, .atom (.lit 0), _ => .done (.pair (.atom (.lit 0)) .empty)
      ⟨⟨.lit 1,.lit 0⟩,⟨.lit 1,.lit 0⟩,.zero⟩
  | .drop, .pair (.atom spare) (.words rs), _ => .done (.atom (.lit 0))
      ⟨⟨.lit 1,.lit 0⟩,⟨.lit 0,(Quantity.lit 1).add ((Runs.size n rs).add spare)⟩,.zero⟩
  | .drop, .pair (.atom spare) .empty, _ => .done (.atom (.lit 0))
      ⟨⟨.lit 1,.lit 0⟩,⟨.lit 0,(Quantity.lit 1).add spare⟩,.zero⟩
  | .snapshot, .pair (.atom (.lit 0)) .empty, _ =>
    .done (.pair (.pair (.atom (.lit 0)) .empty) (.atom (.lit 0))) .zero
  | .stream f fs key pos args limit, .pair (.pair (.atom (.lit 0)) .empty) a, s =>
    match Emission.prepare n fs key pos args a f with
    | none => .unsupported
    | some q => .measure q (.produce q a args.cost limit s)
  | .stream f fs key pos args limit, .pair (.pair (.atom spare) (.retained d false)) a, s =>
    match Emission.prepare n fs key pos args a f d with
    | none => .unsupported
    | some q => .measure q (.extend q d spare a args.cost limit s)
  | .snapshot, .pair (.atom spare) (.retained d false), _ =>
    if spare.safe then
      .done (.pair (.pair (.atom spare) (.retained d false)) (.atom (.read spare.emit))) .zero
    else .unsupported
  | _, _, _ => .unsupported

end Lorenz.Owner
