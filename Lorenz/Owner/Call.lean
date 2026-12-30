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

/-- One guest reader in every format. Only the extension format uses
the extra destination. Both arrays start dense or are returned owners. -/
structure Invocation where
  input : List Word
  args : List Word
  fuel : Word
  space : Word
  depth : Word
  spare : Word := 0
  dst : List Word := []
  dstSpare : Word := 0

structure Invocation.Valid (r : Invocation) (limit : Nat) (o : Origin) : Prop where
  fits : r.input.length < 2^32
  room : r.spare.toNat ≤ o.bound
  dstFits : r.dst.length < 2^32
  dstRoom : r.dstSpare.toNat ≤ o.bound
  dstLimit : r.dst.length ≤ limit

namespace Format

def words (f : Format) (o : Origin) (r : Invocation) :=
  r.fuel::r.space::r.depth::match f with
    | .extend => Extend.words o r.dst.length r.dstSpare r.spare r.args
    | _ => o.words r.spare r.args

def prior (f : Format) (o : Origin) (r : Invocation) :=
  match f with
  | .extend => Extend.prior o r.dst.length r.input.length r.dstSpare.toNat r.spare.toNat
  | _ => o.prior r.input.length r.spare.toNat

def read (f : Format) (r : Invocation) : List Word → Option Observation :=
  match f with
  | .append => decode r.input
  | .rewrite retains => footer retains r.input
  | .extend => Extend.read r.dst r.input r.spare.toNat

def view (f : Format) (r : Invocation) : Fact.Tree :=
  let base := Fact.Tree.pair (bufferSize.view (owned r.input r.spare.toNat)) (wordView r.args)
  match f with
  | .extend => .pair (bufferSize.view (owned r.dst r.dstSpare.toNat)) base
  | _ => base

theorem count (f : Format) (o : Origin) {ks : List String} {r : Invocation}
    (h : ks.length = r.args.length) : (f.words o r).length = (params (f.keys o ks)).length := by
  cases f <;> simp only [words,params,keys,List.length_cons,o.arity r.spare h,
    Extend.arity o r.dst.length r.dstSpare r.spare h]

def pack (f : Format) {ks : List String} (r : Invocation)
    (arity : ks.length = r.args.length) (fs : Fields) (ok : f.arguments fs = some ks) :
    {x : Value fs // (layout fs).measure.view x = f.view r} := by
  cases f with
  | append | rewrite => exact Owner.pack r.input r.args r.spare.toNat arity fs ok
  | extend =>
    simp only [arguments] at ok
    split at ok
    · rename_i k tail
      obtain ⟨a,h⟩ := Owner.pack r.input r.args r.spare.toNat arity tail ok
      refine ⟨(owned r.dst r.dstSpare.toNat,a),?_⟩
      change Fact.Tree.pair (bufferSize.view _) ((layout tail).measure.view a) = _
      rw [h]
      rfl
    · contradiction

end Format

namespace Artifact
variable {p : Procedure} {limit : Nat} {o : Origin} (a : Artifact p limit o)
    (r : Invocation) (arity : a.keys.length = r.args.length)

theorem shape : a.entry.provider.readers.length = 1 ∧
    a.entry.provider.params.length = (params (a.format.keys o a.keys)).length := by
  unfold entry format
  cases a.code <;> exact ⟨rfl,rfl⟩

include arity in
theorem count : (a.format.words o r).length = a.entry.provider.params.length :=
  (a.format.count o arity).trans a.shape.2.symm

def request : Option Observation :=
  let x := (a.format.pack r arity _ a.layoutOk).val
  let b : Budget := ⟨r.fuel.toNat,r.space.toNat,r.depth.toNat⟩
  (funded p.invoke.code (a.format.prior o r) x b).map (observeResult (layout p.body.ys).measure)

theorem offer (valid : r.Valid limit o) (len : r.input.length ≤ limit) :
    (a.entry.offer [r.input] (a.format.words o r)).map (a.format.read r) =
      (a.request r arity).map some := by
  obtain ⟨ks,w,code,bound,_,unique⟩ := a
  have packed := (code.format.pack r arity _ bound).property
  cases code with
  | append script generated =>
    simp only [entry,Lowering.entry,Script.improve_offer]
    exact w.offer_funded generated unique r.input len valid.fits r.args arity r.spare valid.room _
      packed r.fuel r.space r.depth
  | rewrite b safe generated =>
    exact w.offer_transform generated unique safe r.input len valid.fits r.args arity r.spare valid.room _
      packed r.fuel r.space r.depth
  | extend b safe generated =>
    exact Extend.offer w generated unique safe r.dst r.input r.args arity r.fuel r.space r.depth
      r.dstSpare r.spare valid.dstRoom valid.room valid.dstLimit len valid.dstFits valid.fits _ packed

end Artifact
end Lorenz.Owner
