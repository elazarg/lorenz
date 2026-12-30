import Lorenz.Owner.ExtendCommit
import Lorenz.Owner.ExtendInput

/-!
# Append a measured suffix while keeping both original owners

Only the source supplies words to the guest. The caller retains the
destination and lends its length and spare. The decoding proof can
therefore choose any contents for that prefix.
-/
namespace Lorenz.Owner.Extend
open Scalar Static Store Loan.Measured

def versions (p : Plan) (ks : List String) (limit : Nat) (o : Origin) (lift : Bool) :
    Option Change :=
  let n := size limit
  let fee := charge limit o
  let paths := (p.paths n (initial ks limit o) (available fee)).prune
  (paths.retryWith (commit (length limit) o.spare) n fee lift).map fun (a,b) => .speculative a b

def changes (p : Plan) (ks : List String) (limit : Nat) (o : Origin) : Option Change :=
  Change.choose (keys o ks) limit (versions p ks limit o)

private def savedWord (dst : List Scalar.Word) (i : Nat) := dst[i]?.getD 0

private theorem held (dst : List Scalar.Word) {μ : Rewrite} (h : μ.saved = savedWord dst) :
    μ.prefix dst.length = dst := by
  rw [Rewrite.prefix,h]
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [savedWord,List.getElem?_eq_getElem hi]

theorem offer {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code)
    {ks : List String} {limit : Nat} {b : Change} {o : Origin}
    (generated : changes w.plan ks limit o = some b) (unique : Distinct (keys o ks))
    (valid : ks.all safeName)
    (dst xs args : List Scalar.Word) (count : ks.length = args.length)
    (fuel space depth ds ss : Scalar.Word)
    (droom : ds.toNat ≤ o.bound) (sroom : ss.toNat ≤ o.bound)
    (dlimit : dst.length ≤ limit) (slimit : xs.length ≤ limit)
    (dfits : dst.length < 2^32) (sfits : xs.length < 2^32)
    (a : α) (packed : i.view a = .pair (bufferSize.view (owned dst ds.toNat))
      (.pair (bufferSize.view (owned xs ss.toNat)) (wordView args))) :
    Returns ((transform b (keys o ks) limit).offer [xs]
      (fuel::space::depth::words o dst.length ds ss args))
      ((funded code (prior o dst.length xs.length ds.toNat ss.toNat) a
        ⟨fuel.toNat,space.toNat,depth.toNat⟩).map (observeResult j))
      (read dst xs ss.toNat) := by
  let s := Stream.Frame.start ["input"] (params (keys o ks)) [xs]
    (fuel::space::depth::words o dst.length ds ss args)
  have load := fun {v : Env} (same : ∀ k, safeName k → v k = s.env k)
      {μ : Rewrite} (h : μ.saved = savedWord dst) =>
    loaded dst xs fuel space depth ds ss droom sroom unique valid count dlimit slimit dfits sfits
      same μ (held dst h)
  have input := (load (v := s.env) (μ := { Rewrite.keep with saved := savedWord dst })
    (fun _ _ => rfl) rfl).2.1
  have len (v : Env) (same : ∀ k, safeName k → v k = s.env k) :
      (size limit).eval v = xs.length :=
    read_size v slimit sfits ((same "len(input)" (by decide)).trans input)
  have clear := fresh (keys o ks) (safe o valid) xs _ fuel space depth (arity o dst.length ds ss count)
  have close {q : Emission} {t : Stream.Frame} {μ : Rewrite} (h : μ.saved = savedWord dst)
      (same : ∀ k, safeName k → t.env k = s.env k) (paid : q.Agrees xs t.env μ)
      (live : t.stopped = false) (mark : t.sink.mark = 0) (sent : t.output.reverse = μ.output t.env) :
      Paths.SoundAt (commit (length limit) o.spare) (read dst xs ss.toNat) xs t μ q := by
    obtain ⟨_,_,d,spare,_⟩ := load same h
    intro u out body ok
    have report := commit_ok paid live mark sent u out ok
    rw [d,held dst h,spare] at report
    exact report
  obtain ⟨lift,selected⟩ := Change.selected generated
  unfold versions at selected
  obtain ⟨⟨left,right⟩,made,rfl⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨v,μ,r,same,h,pick,wire⟩ :=
    Paths.retryWith_ok (s := s) (savedWord dst) len clear input rfl rfl rfl close _ _ made
  obtain ⟨money,_,_,_,view,fee⟩ := load same h
  rw [Paths.pick_prune] at pick
  have step := Plan.paths_ok (len _ same) w.plan _ _ pick
  rw [view,← packed,available_eval,money,fee] at step
  rw [money,fee] at wire
  rw [← w.funded_result a _ (prior_valid ..) _ _ step]
  exact wire

end Lorenz.Owner.Extend
