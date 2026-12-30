import Lorenz.Owner.Export

/-!
# From a selected export to its typed call

The input shape check constructs the same layout as the elaborator.
A report observes arbitrary words, sizes and tags. The proof includes
the refunded amounts and the branch that retains the input owner.
-/
namespace Lorenz.Owner
open Named Static Store

private def words : (fs : Fields) → (args : List Word) →
    fs.all (fun f => f.2 == .word) → fs.length = args.length →
    {x : Value fs // (layout fs).measure.view x = wordView args}
  | [], [], _, _ => ⟨(),rfl⟩
  | [], _::_, _, h => nomatch h
  | _::_, [], _, h => nomatch h
  | (_,k)::fs, x::xs, h, len => by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,rest⟩ := h
    obtain ⟨a,ha⟩ := words fs xs rest (Nat.succ.inj len)
    refine ⟨(x,a),?_⟩
    change Fact.Tree.pair (.atom x.toNat) ((layout fs).measure.view a) = _
    rw [ha]
    rfl

def pack {keys : List String} (xs args : List Word) (spare : Nat) (arity : keys.length = args.length)
    (fs : Fields) (ok : arguments fs = some keys) :
    {x : Value fs // (layout fs).measure.view x = .pair (bufferSize.view (owned xs spare)) (wordView args)} := by
  unfold arguments at ok
  split at ok
  · rename_i k fs
    split at ok
    · rename_i scalars
      cases ok
      obtain ⟨a,h⟩ := words fs args scalars (by simpa using arity)
      refine ⟨(owned xs spare,a),?_⟩
      change Fact.Tree.pair (bufferSize.view _) ((layout fs).measure.view a) = _
      rw [h]
    · contradiction
  · contradiction

namespace Artifact
variable {p : Procedure} {limit : Nat} {o : Origin} (a : Artifact p limit o)
    (xs args : List Word) (arity : a.keys.length = args.length) (fuel space depth spare : Word)

def request : Option Observation :=
  let x := (pack xs args spare.toNat arity _ a.layoutOk).val
  let b : Budget := ⟨fuel.toNat,space.toNat,depth.toNat⟩
  (funded p.invoke.code (o.prior xs.length spare.toNat) x b).map (observeResult (layout p.body.ys).measure)

theorem offer (room : spare.toNat ≤ o.bound) (len : xs.length ≤ limit) (fits : xs.length < 2^32) :
    (a.entry.offer [xs] (fuel::space::depth::o.words spare args)).map (a.format.read xs) =
      (a.request xs args arity fuel space depth spare).map some := by
  unfold entry format
  cases a.code with
  | append s generated =>
    rw [Lowering.entry,Script.improve_offer]
    exact a.source.offer_funded generated a.unique xs len fits args arity spare room _
      (pack xs args spare.toNat arity _ a.layoutOk).property fuel space depth
  | rewrite b safe generated =>
    exact a.source.offer_transform generated a.unique safe xs len fits args arity spare room _
      (pack xs args spare.toNat arity _ a.layoutOk).property fuel space depth

end Artifact
end Lorenz.Owner
