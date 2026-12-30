import Lorenz.Plugin.Prepare
import Lorenz.Plugin.Meter
import Lorenz.Plugin.Saves
import Lorenz.Plugin.Read

/-!
# What a checked plugin guarantees

Read a supported WebAssembly module as structured instruction sequences.
The longest reader is checked before the two price tests. All three budgets
are checked before a scan. The only call is in the terminal sequence.
The stream's validity flag decides whether the output is eligible for it.
-/
namespace Lorenz.Plugin
open Wasm

def allowance (steps cells frames : Word) : Budget :=
  ⟨steps.toNat,cells.toNat,frames.toNat⟩

def Plan.gates (p : Plan) (w : Env) (saves : Batches := {}) : Option Bool := do
  let initial := p.gateEnv w
  if ¬ p.accepts w then return false
  let u ← Saves.run initial p.arity saves.early
  let work ← p.steps.eval u
  if (w 1).toNat < work.toNat then return false
  let v ← Saves.run u (p.arity + saves.early.length) saves.late
  let room ← p.cells.eval v
  if (w 2).toNat < room.toNat then return false
  return decide (0 < (w 3).toNat)

/-- Both single-pass entries and composed wrappers use this gate. Prices
need only be representable inside the tested length range. -/
theorem Plan.gates_after (p : Plan) (w : Env) (q : Budget)
    {saves : Batches} {u v : Env}
    (size : p.accepts w)
    (early : Saves.run (p.gateEnv w) p.arity saves.early = some u)
    (late : Saves.run u (p.arity + saves.early.length) saves.late = some v)
    (steps : ∃ t, p.steps.eval u = some t ∧ t.toNat = q.steps)
    (cells : ∃ t, p.cells.eval v = some t ∧ t.toNat = q.cells)
    (frames : q.frames = 1) :
    p.gates w saves = some (decide (q.steps ≤ (w 1).toNat ∧
      q.cells ≤ (w 2).toNat ∧ q.frames ≤ (w 3).toNat)) := by
  obtain ⟨a,hu,vu⟩ := steps
  obtain ⟨b,hv,vv⟩ := cells
  simp only [gates,ite_eq_right (not_not_intro size),early,late,hu,hv,bind,
    Option.bind_some,vu,vv,frames,pure]
  split <;> (try split) <;>
    simp only [Option.some.injEq] <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> omega

theorem Plan.gates_quote (p : Plan) (w : Env) (q : Budget)
    (size : p.accepts w)
    (steps : ∃ t, p.steps.eval (p.gateEnv w) = some t ∧ t.toNat = q.steps)
    (cells : ∃ t, p.cells.eval (p.gateEnv w) = some t ∧ t.toNat = q.cells)
    (frames : q.frames = 1) :
    p.gates w = some (decide (q.steps ≤ (w 1).toNat ∧
      q.cells ≤ (w 2).toNat ∧ q.frames ≤ (w 3).toNat)) :=
  p.gates_after w q size (saves := {}) rfl rfl steps cells frames

def Plan.finish (p : Plan) (r : State) (calls : Word) (host : List Word → Bool) : Outcome :=
  if r.env p.result = 0 then ⟨1,none⟩
  else if calls.toNat = 0 then ⟨2,none⟩
  else
    let payload := r.output.reverse
    ⟨if host payload then 4 else 3,some payload⟩

def Plan.execute (p : Plan) (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)
    (host : List Word → Bool) : Option Outcome := do
  let s := initial rs args steps cells frames calls
  if ← p.gates s.env then
    let r ← p.body.eval rs s
    return p.finish r calls host
  else return ⟨0,none⟩

namespace Prepared
variable {e : Entry} (c : Prepared e) (rs : Stream.Readers) (args : List Word) (steps cells frames calls : Word)

theorem priced (ns : List Nat) (len : span ns < 2^32)
    (count : ns.length = e.provider.readers.length) :
    let w := Scalar.values (arguments ns args steps cells frames calls)
    Prices c.plan e ns (c.plan.gateEnv w) ∧
      (c.plan.accepts w ↔ Within ns e.limit e.caps) := by
  have room : Caps.base e.caps e.limit c.plan.readers +
      Caps.maxWidth e.provider e.caps e.limit ≤ 2^30 := by
    have h := c.memory
    rw [Plan.scratch,c.dense,c.caps,c.limit] at h
    simp only at h
    omega
  have quote := prices ns args steps cells frames calls len count c.readers c.arity
    c.regs.1 c.time c.space c.clock room
  refine ⟨quote,?_⟩
  simp only [Plan.accepts,quote.size,c.limit,c.caps,
    c.plan.lengths_arguments ns args steps cells frames calls len (count.trans c.readers.symm),Within]

theorem gates (len : span (sizes rs) < 2^32) (count : rs.length = e.provider.readers.length) :
    c.plan.gates (initial rs args steps cells frames calls).env =
      some (e.admitted (sizes rs) (allowance steps cells frames)) := by
  rw [initial_env]
  let w := Scalar.values (arguments (sizes rs) args steps cells frames calls)
  obtain ⟨quote,gate⟩ := c.priced args steps cells frames calls (sizes rs) len (by simpa using count)
  change c.plan.gates w = _
  by_cases le : Within (sizes rs) e.limit e.caps
  · rw [Entry.admitted, ite_eq_left le]
    exact c.plan.gates_quote w (e.quote (sizes rs))
      (gate.mpr le) (quote.steps le) (quote.cells le) rfl
  · rw [Entry.admitted, ite_eq_right le]
    have fail : ¬ c.plan.accepts w := mt gate.mp le
    simp only [Plan.gates,ite_eq_left fail,pure]

theorem pass (count : rs.length = e.provider.readers.length)
    (arity : args.length = e.provider.params.length) (size : Within (sizes rs) e.limit e.caps) :
    ∃ r, c.plan.body.eval rs (initial rs args steps cells frames calls) = some r ∧
      r.output.reverse = (e.provider.run rs args).1 ∧
      r.env c.plan.result = (e.provider.run rs args).2 ∧
      r.sink = (e.provider.pass rs args).1.sink ∧
      r.sink.high ≤ e.provider.width (span (sizes rs)) := by
  have len := Nat.lt_of_le_of_lt size.1 c.limit_fits
  obtain ⟨specialize,_,lowered,sound⟩ := c.code
  have fits (i : Nat) : (Stream.readAt rs i).length ≤ e.searchLimit specialize i := by
    unfold Entry.searchLimit
    split
    case isFalse =>
      exact Nat.le_pred_of_lt (Nat.lt_of_le_of_lt
        (Stream.length_readAt rs i _ (bounded rs)) len)
    refine Nat.le_trans ?_ (Caps.get_le size i)
    simp only [sizes, Stream.readAt, List.getElem?_map]
    cases rs[i]? <;> exact Nat.le_refl _
  have lengths : ∀ i, i < e.provider.readers.length →
      ((initial rs args steps cells frames calls).env (lenSlot i)).toNat =
        (Stream.readAt rs i).length := by
    intro i hi
    have hit : i < (sizes rs).length := by simpa [count] using hi
    have ok := Nat.lt_of_le_of_lt (span_mem (List.getElem_mem hit)) len
    rw [initial_env,lengthArgument _ _ _ _ _ _ i hit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok]
    simp [sizes,Stream.readAt,List.getElem?_eq_getElem (show i < rs.length by omega)]
  rw [sound]
  obtain ⟨r,hr,⟨out,vars,_⟩,_⟩ := lower_sound lowered (slot_inj _) rs _
    (e.provider.start rs args)
    ⟨rfl,initial_ok _ rs args steps cells frames calls count arity c.distinct e.positive,rfl⟩ 0 rfl
    (slot_lt _) (readers_fit _ c.distinct) lengths fits
  refine ⟨r,hr,congrArg (fun s : Stream.Sink => s.data.reverse) out,vars _ _ c.result,out,?_⟩
  rw [out]
  exact (e.pass_bounded rs args).2

theorem correct (host : List Word → Bool) (len : span (sizes rs) < 2^32)
    (count : rs.length = e.provider.readers.length) (arity : args.length = e.provider.params.length) :
    c.plan.execute rs args steps cells frames calls host =
      some (e.run rs args (allowance steps cells frames) calls.toNat host) := by
  simp only [Plan.execute, c.gates rs args steps cells frames calls len count,
    bind, Option.bind_some, Entry.run]
  split
  · rename_i allow
    obtain ⟨r,hr,out,flag,_⟩ := c.pass rs args steps cells frames calls count arity
      ((e.admitted_iff ..).mp allow).1
    simp only [hr,Option.bind_some,pure,Plan.finish,out,flag,settle_eq]
    by_cases empty : calls.toNat = 0
    · simp [empty]
    · simp [empty,Nat.pos_of_ne_zero empty]
  · rfl

end Prepared
end Lorenz.Plugin
