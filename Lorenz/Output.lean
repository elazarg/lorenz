import Lorenz.QuotaNames

/-!
# Portable delivery under arbitrary procedure replacement

Select the same observation channel as the linked verifier. The audit
stack may lose an earlier prefix after a call with private releases.
The published stack remains exact across such a call.
-/
namespace Lorenz.Static
open Store Fact

structure Output where
  complete : Bool
  arrays : List (List Word)
  deriving Repr, DecidableEq

namespace Output

def Describes (r : Output) (ys : List (List Word)) : Prop :=
  ∃ earlier, earlier ++ r.arrays = ys ∧ (r.complete = true → earlier = [])

private def unknown : Output := ⟨false,[]⟩

private theorem unknown_ok (ys : List (List Word)) : unknown.Describes ys :=
  ⟨ys,List.append_nil _,by intro h; contradiction⟩

/-- Combine a periodic invariant with an independently exact length.
Never materialize more than one public observation can request. -/
private def expand (m : Mark) (block tail : List Word) : Option (List Word) :=
  if block.length = 0 then some tail
  else match Transfer.exactAmount m with
    | none => none
    | some t =>
      let n := t.eval (.atom 0)
      if n ≤ 4096 then some (copiesOf block ((n - tail.length) / block.length) ++ tail)
      else none

private theorem expand_ok {m : Mark} {block tail ys : List Word} {k : Nat}
    (size : Holds (.atom 0) m (.atom (copiesOf block k ++ tail).length))
    (ok : expand m block tail = some ys) : copiesOf block k ++ tail = ys := by
  unfold expand at ok
  split at ok
  · rename_i empty
    have z := List.length_eq_zero_iff.mp empty
    subst block
    cases ok
    simp
  · rename_i nonempty
    split at ok <;> try contradiction
    rename_i t found
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    have l := Transfer.exactAmount_ok size found
    rw [l,List.length_append,copiesOf_length,Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero nonempty)]

private def readWords (m : Mark) : Option (List Word) :=
  match m.origin with
  | some ⟨.copies ps,ts⟩ => expand m.size (evalWords (.atom 0) ps) (evalWords (.atom 0) ts)
  | _ => if Transfer.ceiling m.size = some 0 then some [] else none

private theorem words_ok {m : Mark} {xs ys : List Word}
    (h : Holds (.atom 0) m (.words xs)) (ok : readWords m = some ys) : xs = ys := by
  unfold readWords at ok
  split at ok
  · rename_i ps ts eq
    obtain ⟨pre,⟨_,k,seen⟩,same,_⟩ := h.origin _ eq
    have size := h.size
    rw [Tree.words.inj same,seen] at size ⊢
    exact expand_ok size ok
  · split at ok
    · rename_i empty
      cases ok
      have := Transfer.ceiling_ok h.size empty
      simpa using this
    · contradiction

/-- Stop at the first unknown array in the reverse history. -/
def read : Mark → Output
  | .atom .. | .difference .. => ⟨true,[]⟩
  | .pair a t =>
    match readWords a with
    | none => unknown
    | some xs =>
      let r := read t
      ⟨r.complete,r.arrays ++ [xs]⟩
  | _ => unknown

private def stack (xs : List (List Word)) : Tree :=
  xs.foldr (fun ws t => .pair (.words ws) t) (.atom 0)

private theorem read_ok {m : Mark} (ys : List (List Word))
    (h : Holds (.atom 0) m (stack ys)) : (read m).Describes ys.reverse := by
  induction ys generalizing m with
  | nil =>
    cases m <;> try contradiction
    · exact unknown_ok _
    all_goals exact ⟨[],rfl,fun _ => rfl⟩
  | cons y ys ih =>
    change Holds _ m (.pair (.words y) (stack ys)) at h
    cases m <;> try contradiction
    case unknown => exact unknown_ok _
    case pair a t =>
      rw [read]
      split
      · exact unknown_ok _
      · rename_i ws found
        have same := words_ok h.1 found
        obtain ⟨earlier,eq,full⟩ := ih h.2
        exact ⟨earlier,by simp [← List.append_assoc,eq,same],full⟩

theorem read_record {ch : Channel} {m : Mark} {es : List Event}
    (h : Holds (.atom 0) m (Releases.record ch (.atom 0) es)) :
    (read m).Describes ((es.filterMap ch.buffer?).map Buffer.data) := by
  let ys := (es.filterMap ch.buffer?).map Buffer.data
  have eq : stack ys.reverse = Releases.record ch (.atom 0) es := by
    simp [stack,ys,List.foldr_reverse,List.foldl_map,Releases.record]
  rw [← eq] at h
  simpa using read_ok ys.reverse h

def proves (r : Output) : Verify.Observation → Bool
  | .any => true
  | .suffix ys => ys.isSuffixOf r.arrays
  | o => r.complete && o.accepts (r.arrays.map Buffer.ofList)

theorem proves_sound {r : Output} {o : Verify.Observation} {bs : List Buffer}
    (ok : r.proves o = true) (facts : r.Describes (bs.map Buffer.data)) :
    o.accepts bs = true := by
  obtain ⟨earlier,same,full⟩ := facts
  cases o with
  | any => rfl
  | suffix ys =>
    obtain ⟨tail,ht⟩ := List.isSuffixOf_iff_suffix.mp
      (show ys.isSuffixOf r.arrays = true from ok)
    exact List.isSuffixOf_iff_suffix.mpr ⟨earlier ++ tail, by rw [List.append_assoc,ht,same]⟩
  | first | exact | published =>
    simp only [proves] at ok
    obtain ⟨yes,proved⟩ := Bool.and_eq_true_iff.mp ok
    rw [full yes,List.nil_append] at same
    rw [same] at proved
    cases bs <;> simp [Verify.Observation.accepts,Buffer.ofList,Function.comp_def] at proved ⊢ <;> exact proved

end Output

namespace Block

def resultsAt (p : Block unitSize unitSize) (funded : Bool) (ch : Channel) : List Output :=
  let initial := Mark.known (.lit 0)
  let exits := p.releases.analyze funded ch Analysis.allowance (.pair initial initial)
  exits.map fun m => Output.read m.snd

def outputsFor (p : Block unitSize unitSize) := p.resultsAt false

def fundedOutputs (p : Block unitSize unitSize) := p.resultsAt true

def outputs (p : Block unitSize unitSize) := p.outputsFor .audit

theorem resultsAt_cover (p : Block unitSize unitSize) (funded : Bool)
    (ch : Channel) (e : Providers) (s : Nat)
    (clear : funded = true → Clear ((p.link e).history sem observe () s)) :
    ∃ r ∈ p.resultsAt funded ch, r.Describes ((observations ch (p.link e) s).map Buffer.data) := by
  let initial := Mark.known (.lit 0)
  obtain ⟨m,mem,ok⟩ := p.releases.sound_if funded ch e Analysis.allowance () s (.atom 0) clear (.atom 0)
    (.pair initial initial) ⟨known_ok rfl,known_ok rfl⟩
  rw [observations_eq]
  exact ⟨_,List.mem_map.mpr ⟨m,mem,rfl⟩,Output.read_record ok.snd⟩

theorem outputsFor_cover (p : Block unitSize unitSize) (ch : Channel) (e : Providers) (s : Nat) :
    ∃ r ∈ p.outputsFor ch, r.Describes ((observations ch (p.link e) s).map Buffer.data) :=
  p.resultsAt_cover false ch e s (by simp)

theorem outputs_cover (p : Block unitSize unitSize) (e : Providers) (s : Nat) :
    ∃ r ∈ p.outputs, r.Describes ((drops (p.link e) s).map Buffer.data) :=
  p.outputsFor_cover .audit e s

theorem proves_output {p : Block unitSize unitSize} {o : Verify.Observation}
    (ok : (p.outputsFor o.channel).all (·.proves o) = true) (e : Providers) (s : Nat) :
    o.accepts (observations o.channel (p.link e) s) = true := by
  obtain ⟨_,mem,facts⟩ := p.outputsFor_cover o.channel e s
  exact Output.proves_sound (List.all_eq_true.mp ok _ mem) facts

/-- At or above the portable storage quote, no allocation refusal can
occur. Over-limit requests and opaque calls still need separate evidence. -/
theorem proves_funded {p : Block unitSize unitSize} {o : Verify.Observation}
    (ok : (p.fundedOutputs o.channel).all (·.proves o) = true) (e : Providers) (s : Nat)
    (above : p.portableQuote.cells.peak ≤ s) :
    o.accepts (observations o.channel (p.link e) s) = true := by
  obtain ⟨_,mem,facts⟩ := p.resultsAt_cover true o.channel e s (fun _ => p.portableClear e s above)
  exact Output.proves_sound (List.all_eq_true.mp ok _ mem) facts

/-- Keep every unconditional proof. The two searches can hit their
analysis limits at different places in the same program. -/
def provesAtQuote (p : Block unitSize unitSize) (o : Verify.Observation) : Bool :=
  (p.fundedOutputs o.channel).all (·.proves o) ||
  (p.outputsFor o.channel).all (·.proves o)

theorem provesAtQuote_sound {p : Block unitSize unitSize} {o : Verify.Observation}
    (ok : p.provesAtQuote o = true) (e : Providers) (s : Nat)
    (above : p.portableQuote.cells.peak ≤ s) :
    o.accepts (observations o.channel (p.link e) s) = true := by
  cases Bool.or_eq_true_iff.mp ok with
  | inl yes => exact proves_funded yes e s above
  | inr yes => exact proves_output yes e s

/-- The entire published list, including its order and length, is fixed
across conforming calls even when private releases vary. -/
theorem published_eq {p : Block unitSize unitSize} {ys : List (List Word)}
    (ok : (p.outputsFor .published).all (·.proves (.published ys)) = true)
    (e : Providers) (s : Nat) :
    (publications (p.link e) s).map Buffer.data = ys :=
  of_decide_eq_true (proves_output (o := .published ys) ok e s)

end Block
end Lorenz.Static

namespace Lorenz.Named
open Store Static

theorem Parsed.portable_output {root : Modules.Project} (p : Parsed root) (b : Budget)
    (budget : p.block.portableCheck b = true) {costs : SpendingGoals}
    (paid : coversSpending p.pool.ranges costs = true) {o : Verify.Observation}
    (result : (p.block.outputsFor o.channel).all (·.proves o) = true) (env : Providers)
    (s : Nat) (more : b.cells ≤ s) :
    Verify.Holds (p.block.link env) ⟨b.steps,b.frames,o,costs⟩ s := by
  have ok := p.portable_goal b budget paid env s more
  exact ⟨ok.1,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok.2).1,
    Block.proves_output result env s⟩⟩

/-- One budget discharges both conditional analyses. -/
theorem Parsed.funded_output {root : Modules.Project} (p : Parsed root) (b : Budget)
    (budget : p.block.portableCheck b = true) {costs : SpendingGoals}
    (paid : coversSpending p.pool.fundedRanges costs = true) {o : Verify.Observation}
    (result : p.block.provesAtQuote o = true) (env : Providers)
    (s : Nat) (more : b.cells ≤ s) :
    Verify.Holds (p.block.link env) ⟨b.steps,b.frames,o,costs⟩ s := by
  have ok := p.goalAt true b budget paid env s more
  have fits : p.block.portableQuote.Fits b := of_decide_eq_true budget
  exact ⟨ok.1,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok.2).1,
    Block.provesAtQuote_sound result env s (Nat.le_trans fits.2.1 more)⟩⟩

end Lorenz.Named
