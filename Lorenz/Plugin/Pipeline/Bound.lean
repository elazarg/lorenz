import Lorenz.Plugin.Pipeline.Ceiling
import Lorenz.Plugin.Pipeline.Gate
import Lorenz.Plugin.Pipeline.Mono

/-!
# The pipeline meter respects both ceilings

An admitted request enters with exact reader lengths. At each call both
the published width and the linked body's emission bound cover the first
reader of the next call. Subsequent readers retain their exact lengths.
The deployment ceiling uses the stage's fixed capacities or the
preceding width and the external stride.
-/
namespace Lorenz.Plugin.Pipeline
open Wasm (Cost Env Word)
open Memory (inputTest priceTest wordTest ret gateMeter terminal)
open Lorenz.Stream (Readers)

private theorem append_mono {a b A B : Cost} (ha : a.Le A) (hb : b.Le B) :
    (appendCost a b).Le (appendCost A B) := by
  simp only [Cost.Le, appendCost] at *
  omega

private theorem before (a b : Cost) : a.Le (appendCost a b) := by
  simp only [Cost.Le, appendCost]
  omega

private theorem after (a b : Cost) : b.Le (appendCost a b) := by
  simp only [Cost.Le, appendCost]
  omega

private theorem price_mono {a b : Cost} (h : a.Le b) : (priceTest a).Le (priceTest b) := by
  simp only [Cost.Le, priceTest] at *
  omega

private theorem terminal_le (flag calls : Word) : (terminal flag calls).Le (terminal 1 1) := by
  change (terminal flag calls).Le ⟨12,2,1⟩
  unfold terminal Cost.Le
  split <;> (try split) <;> decide

private theorem gate_path (p : Plan) (w : Env) (saves : Batches) :
    let path := gateMeter p w saves
    path.2.Le (if path.1 = some true then checks p saves else appendCost (checks p saves) ret) := by
  have early := append_mono (.refl (inputTest p)) (Saves.spent_le (p.gateEnv w) p.arity saves.early)
  have prep : (appendCost (inputTest p) (Saves.cost saves.early)).Le (checks p saves) :=
    (before ..).trans ((before ..).trans ((before ..).trans (before ..)))
  unfold gateMeter
  dsimp only
  split
  · exact append_mono ((before ..).trans prep) (.refl ret)
  split
  · exact (early.trans prep).trans (before ..)
  rename_i u _
  have time := append_mono early (price_mono (p.steps.spent_le u))
  have late := append_mono time (Saves.spent_le u (p.arity + saves.early.length) saves.late)
  have ready := late.trans ((before _ (priceTest p.cells.cost)).trans (before _ wordTest))
  have work := (before ..).trans ready
  by_cases final : w 3 = 0
  all_goals
    simp only [final, ite_true, ite_false]
    split
    · exact work.trans (before ..)
    split
    · exact append_mono work (.refl ret)
    split
    · exact ready.trans (before ..)
    rename_i v _
    have room := append_mono late (price_mono (p.cells.spent_le v))
    have depth := append_mono room (.refl wordTest)
    have space := (before ..).trans depth
    by_cases trap : p.cells.eval v = none
    · simp only [trap]
      exact space.trans (before ..)
    obtain ⟨b,ok⟩ := Option.ne_none_iff_exists'.mp trap
    simp only [ok]
    split
    · exact append_mono space (.refl ret)
  · exact append_mono depth (.refl ret)
  · exact depth

private theorem forward_mono (a : Call) {x y X Y : Cost} (hx : x.Le X) (hy : y.Le Y) :
    (a.forward x y).Le (a.forward X Y) :=
  append_mono (append_mono (append_mono (.refl _) hx) (.refl _)) hy

private theorem settle_mono (a : Call) {x X : Cost} (hx : x.Le X) (flag calls : Word) :
    (a.settle x flag calls).Le (a.settle X 1 1) :=
  append_mono (append_mono (.refl _) hx) (terminal_le flag calls)

namespace Lowered
variable {c : Pipeline} (d : Lowered c) (g : Plan) (s : Slots) (b : Buffers) (prior : Option Nat)

/-- A return on denial or invalid intermediate can always be paid
from the unexecuted suffix, which includes a publication path. -/
private theorem ret_le (shape : Option (List Nat)) (priced : List Word) :
    ret.Le (d.ceiling g s b prior shape priced) := by
  induction d generalizing s b prior shape priced with
  | last a =>
    rw [ceiling]
    exact (show ret.Le (terminal 1 1) by unfold Cost.Le; decide).trans (after ..)
  | more a rest ih =>
    rw [ceiling]
    exact (ih _ _ _ _ _).trans (after ..)

private theorem ceiling_le (ns : List Nat) (priced : List Word) :
    (d.ceiling g s b prior (some ns) priced).Le (d.ceiling g s b prior none []) := by
  induction d generalizing s b prior ns priced with
  | last a =>
    simp only [ceiling]
    exact settle_mono _ (Code.withInputs_le ..) 1 1
  | more a rest ih =>
    simp only [ceiling,Option.map_some,Option.map_none,List.drop_nil]
    exact forward_mono _ (Code.withInputs_le ..) (ih _ _ _ _ _)

end Lowered

/-- The head may be shorter than quoted. The quote itself fits the
previous pass's deployment width, or the stride at the first call. -/
private structure Inputs (limit stride : Nat) (caps : List Nat) (prior : Option Nat)
    (xs : List Word) (rs : Readers) (n : Nat) : Prop where
  size : xs.length ≤ n
  valid : Within (n :: sizes rs) limit caps
  head : n ≤ prior.getD stride
  tail : span (sizes rs) ≤ stride

namespace Inputs

variable {limit stride : Nat} {caps : List Nat} {prior : Option Nat}
  {xs : List Word} {rs : Readers} {n : Nat}

private theorem take {e : Entry} {t : Pipeline}
    (h : Inputs e.limit stride (more e t).caps prior xs rs n)
    (sized : (more e t).Sized) {k : Nat} (cut : e.provider.readers.length = k + 1) :
    Inputs e.limit stride e.caps prior xs (rs.take k) n := by
  have valid := prefix_le sized h.valid
  rw [cut,List.take_succ_cons,sizes,← List.map_take] at valid
  refine ⟨h.size,valid,h.head,?_⟩
  rw [sizes,List.map_take]
  exact span_le.mpr fun _ hi => span_le.mp h.tail _ (List.mem_of_mem_take hi)

private theorem lengths (h : Inputs limit stride caps prior xs rs n) (i : Nat) :
    (Stream.readAt (xs :: rs) i).length ≤ (n :: sizes rs)[i]?.getD 0 := by
  cases i with
  | zero => exact h.size
  | succ i =>
    simp only [Stream.readAt,sizes,List.getElem?_cons_succ,List.getElem?_map]
    cases rs[i]? <;> exact Nat.le_refl _

private theorem actual (h : Inputs limit stride caps prior xs rs n) :
    Within (sizes (xs :: rs)) limit caps := by
  obtain ⟨head,tail⟩ := Nat.max_le.mp h.valid.1
  refine ⟨Nat.max_le.mpr ⟨Nat.le_trans h.size head,tail⟩,?_⟩
  by_cases empty : caps = []
  · rw [empty]; rfl
  obtain ⟨len,bound⟩ := (Caps.allows_iff empty).mp h.valid.2
  refine (Caps.allows_iff empty).mpr ⟨len,fun i => ?_⟩
  cases i with
  | zero => exact Nat.le_trans h.size (bound 0)
  | succ i => exact bound (i+1)

private theorem spent (h : Inputs limit stride caps prior xs rs n) (p : Code)
    (args : List Word) (steps cells frames calls : Word) {count : Nat}
    (known : (xs :: rs).length = count) :
    (p.spent (xs :: rs) (initial (xs :: rs) args steps cells frames calls)).Le
      (bodyCeiling p limit stride prior (some (n :: sizes rs)) count caps) := by
  have base := p.spent_le_inputCeiling (xs :: rs) args steps cells frames calls
    (Nat.le_of_eq known.symm) h.actual.1
  apply p.spent_le_withInputs _ _ _ _ _ _ _ (Nat.le_of_eq known.symm) h.lengths
  split
  · cases prior with
    | none => exact base
    | some width =>
      apply p.spent_le_withInputs _ _ _ _ _ _ base (Nat.le_of_eq known.symm)
      intro i
      cases i with
      | zero => exact Nat.le_trans h.size h.head
      | succ i => exact Nat.le_trans (Stream.length_readAt rs i _ (bounded rs)) h.tail
  · exact p.spent_le_withInputs _ _ _ _ _ _ base (Nat.le_of_eq known.symm)
      fun i => Nat.le_trans (h.lengths i) (Caps.get_le h.valid i)

/-- The retained prefix fits both scratch estimates, even when a
checkpoint discarded earlier writes. The structural estimate uses
the same upper bounds on reader lengths as the instruction meter. -/
private theorem retained (h : Inputs limit stride caps prior xs rs n) (e : Entry) (args priced : List Word)
    (high : (e.provider.pass (xs :: rs) args).1.sink.high ≤ e.handoffWidth (sizes (xs :: rs)) priced) :
    (e.provider.run (xs :: rs) args).1.length ≤ requestWidth e (n :: sizes rs) priced := by
  dsimp only [Stream.Func.run,Stream.Frame.output]
  rw [List.length_reverse,Stream.Sink.length_eq]
  refine Nat.le_trans (Stream.Sink.bounded _) (Nat.le_min.mpr ⟨?_,?_⟩)
  · exact Nat.le_trans high (e.handoffWidth_mono priced (e.provider.widthAt_cons_mono (sizes rs) h.size))
  · have peak := (e.provider.body.validFor (xs :: rs) _ h.lengths
      (e.provider.start (xs :: rs) args) 0).2
    rw [show (e.provider.start (xs :: rs) args).sink.high = 0 from rfl, Nat.zero_add] at peak
    exact peak

private theorem next {e : Entry} {t : Pipeline} (h : Inputs e.limit stride (more e t).caps prior xs rs n)
    (sized : (more e t).Sized) {k : Nat} (cut : e.provider.readers.length = k + 1)
    (args priced : List Word) (agree : priced = [] ∨ priced = args) :
    Inputs t.limit stride t.caps (some e.maxWidth)
      (e.provider.run (xs :: rs.take k) (args.take e.provider.params.length)).1 (rs.drop k)
      (requestWidth e (n :: sizes (rs.take k)) priced) := by
  have width : requestWidth e (n :: sizes (rs.take k)) priced ≤ e.maxWidth :=
    Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (e.handoffWidth_le _ _)
      (Caps.width_le _ (h.take sized cut).valid))
  refine ⟨(h.take sized cut).retained e _ _ ?_,?_,width,?_⟩
  · rcases agree with rfl | rfl
    · rw [e.handoffWidth_empty]
      exact (e.pass_priced _ _).2
    · exact (e.handoff_priced _ _).2
  · have valid := next_le sized h.valid width
    simpa only [cut,List.drop_succ_cons,sizes,List.map_drop] using valid
  · rw [sizes,List.map_drop]
    exact span_le.mpr fun _ hi => span_le.mp h.tail _ (List.mem_of_mem_drop hi)

end Inputs

/-- The producer's retained result fits the request width. The suffix
budget covers any replacement up to the retained length and any remaining
call balance. Other grants and arguments stay fixed. -/
def Route.Bounded (r : Route) (steps cells frames calls : Word) (rs : Readers)
    (args : List Word) (width : Nat) (cap : Cost) : Prop :=
  match r with
  | .last a => ((Route.last a).tally steps cells frames calls rs args).Le cap
  | .more a tail =>
    let left := rs.take a.plan.readers
    let init := initial left (args.take a.params) steps cells frames calls
    let v := a.plan.body.meter left init
    let out := v.1.getD init
    ∃ budget, (a.forward v.2 budget).Le cap ∧ ret.Le budget ∧
      out.output.reverse.length ≤ width ∧
      ∀ ys : List Word, ys.length ≤ out.output.reverse.length → ∀ balance : Word,
        (tail.tally steps cells frames balance (ys :: rs.drop a.plan.readers)
          (args.drop a.params)).Le budget

private theorem Route.Bounded.tally_le {r : Route} {steps cells frames calls : Word}
    {rs : Readers} {args : List Word} {width : Nat} {cap : Cost}
    (h : r.Bounded steps cells frames calls rs args width cap) :
    (r.tally steps cells frames calls rs args).Le cap := by
  cases r with
  | last => exact h
  | more a tail =>
    obtain ⟨budget,whole,stop,_,next⟩ := h
    rw [Route.tally]
    refine (forward_mono a (.refl _) ?_).trans whole
    split
    · exact stop
    · exact next _ (Nat.le_refl _) _

private theorem Lowered.bounded {c : Pipeline} (d : Lowered c) (g : Plan) (s : Slots)
    (b : Buffers) (prior : Option Nat) (steps cells frames calls : Word)
    (xs : List Word) (rs : Readers) (args : List Word) (n : Nat)
    (sized : c.Sized)
    (count : (xs :: rs).length = c.readers) (arity : args.length = c.params)
    (fit : Inputs c.limit g.limit c.caps prior xs rs n)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    (d.route g s b).Bounded steps cells frames calls (xs :: rs) args
      (requestWidth c.first ((n :: sizes rs).take c.cut) priced)
      (d.ceiling g s b prior (some (n :: sizes rs)) priced) := by
  induction d generalizing s b prior calls xs rs args n priced with
  | last a =>
    simp only [route,Route.Bounded,Route.tally,ceiling]
    exact settle_mono _ (fit.spent a.plan.body _ _ _ _ _ count) _ _
  | @more e t a rest ih =>
    obtain ⟨k,cut⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e.positive)
    have readers : (atCall a s b g.pages).plan.readers = k+1 := a.readers.trans cut
    have params : (atCall a s b g.pages).params = e.provider.params.length := by
      change a.plan.arity - (4 + a.plan.readers) = _
      rw [a.arity,a.readers,Nat.add_sub_cancel_left]
    simp only [Pipeline.readers,cut,List.length_cons] at count
    rw [Pipeline.params] at arity
    have countIn : (xs :: rs.take k).length = e.provider.readers.length := by
      rw [List.length_cons,List.length_take_of_le (by omega),cut]
    have arityIn : (args.take e.provider.params.length).length = e.provider.params.length :=
      List.length_take_of_le (by omega)
    have countOut (ys : List Word) : (ys :: rs.drop k).length = t.readers := by
      have := t.readers_pos
      rw [List.length_cons,List.length_drop]
      omega
    have arityOut : (args.drop e.provider.params.length).length = t.params := by
      rw [List.length_drop,arity,Nat.add_sub_cancel_left]
    simp only [route,Route.Bounded,ceiling,Option.map_some,readers,params,Pipeline.cut,first,cut,
      List.take_succ_cons,List.drop_succ_cons,
      show (sizes rs).take k = sizes (rs.take k) from List.map_take.symm,
      show (sizes rs).drop k = sizes (rs.drop k) from List.map_drop.symm]
    have work := (fit.take sized cut).spent a.plan.body (args.take e.provider.params.length)
      steps cells frames calls (countIn.trans cut)
    refine ⟨_,forward_mono _ work (.refl _),rest.ret_le ..,?_⟩
    obtain ⟨r,ran,out,_⟩ := a.pass _ _ steps cells frames calls countIn arityIn
      (fit.take sized cut).actual
    have result : (atCall a s b g.pages).plan.body.eval (xs :: rs.take k)
        (initial (xs :: rs.take k) (args.take e.provider.params.length) steps cells frames calls)
        = some r := ran
    simp only [Code.meter_eval,result,Option.getD_some,out]
    have next := fit.next sized cut args priced agree
    refine ⟨next.size,?_⟩
    intro ys shorter balance
    apply Route.Bounded.tally_le
    refine ih _ _ _ balance ys _ _ _ sized.2 (countOut ys) arityOut
      ⟨Nat.le_trans shorter next.size,next.valid,next.head,next.tail⟩ _ ?_
    rcases agree with eq | eq <;> simp [eq]

namespace Prepared
variable {c : Pipeline} (a : Prepared c)

/-- The request ceiling is never larger than the deployment bill,
even when the caller submits lengths outside the accepted domain. -/
theorem boundAt_le (ns : List Nat) (priced : List Word := []) : (a.boundAt ns priced).Le a.bound :=
  append_mono (.refl _) (a.code.ceiling_le ..)

/-- The wrapper checks the whole request before entering the first helper.
A rejected request requires no bound on a helper's input lengths. -/
theorem path_bound (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    let g := Memory.gateMeter a.image.gate (initial rs args steps cells frames calls).env a.image.saves
    if g.1 = some true then
      ∃ cap, a.image.route.Bounded steps cells frames calls rs args
        (requestWidth c.first ((sizes rs).take c.cut) priced) cap ∧
        (appendCost g.2 cap).Le (a.boundAt (sizes rs) priced)
    else g.2.Le (a.boundAt (sizes rs) priced) := by
  have gate := gate_path a.image.gate (initial rs args steps cells frames calls).env a.image.saves
  dsimp only at gate
  simp only [boundAt]
  split
  · rename_i pass
    rw [ite_eq_left pass] at gate
    rw [a.gateMeter rs args steps cells frames calls len count arity,Option.some.injEq] at pass
    have valid := ((c.admitted_iff _ _ _).mp pass).1
    refine ⟨_,?_,append_mono gate (.refl _)⟩
    cases rs with
    | nil =>
      have := c.readers_pos
      rw [List.length_nil] at count
      omega
    | cons xs rs =>
      obtain ⟨head,tail⟩ := Nat.max_le.mp valid.1
      exact a.code.bounded a.gate (Slots.start a.gate) c.buffers none steps cells frames calls
        xs rs args xs.length a.sized count arity ⟨Nat.le_refl _,valid,head,tail⟩ priced agree
  · rename_i deny
    rw [ite_eq_right deny] at gate
    exact gate.trans (append_mono (.refl _) (a.code.ret_le ..))

theorem tally_le (rs : Readers) (args : List Word) (steps cells frames calls : Word)
    (len : span (sizes rs) < 2^32) (count : rs.length = c.readers) (arity : args.length = c.params)
    (priced : List Word) (agree : priced = [] ∨ priced = args) :
    (a.image.tally rs args steps cells frames calls).Le (a.boundAt (sizes rs) priced) := by
  have path := a.path_bound rs args steps cells frames calls len count arity priced agree
  dsimp only at path
  simp only [Image.tally]
  split
  · rename_i hit
    rw [ite_eq_left hit] at path
    obtain ⟨_,route,cap⟩ := path
    exact (append_mono (.refl _) route.tally_le).trans cap
  · rename_i miss
    rwa [ite_eq_right miss] at path

end Prepared
end Lorenz.Plugin.Pipeline
