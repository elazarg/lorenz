import Lorenz.Stream.Fusion.Combine

/-!
# One validation or processing visit

Track the actual validity word and sink. All reads during the
processing step agree with an independent accumulator. The validator
needs only the read-only part of the initial frame and a complete row.
Partial probes write private fields that no subsequent visit can see.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

open Validation (Mode)
namespace Rule

variable (r : Rule)

structure Tracks (start : Frame) (v : Bool) (acc : Frame) (env : Env) (sink : Sink) : Prop where
  valid : (env r.valid != 0) = v
  original : v → env r.valid = start.env r.valid
  fixed : r.Fixed env start.env
  words : sink = acc.sink
  rest : Agree r.hidden env acc.env

def bad (start : Frame) (ws : List Word) : Bool :=
  ws.length == r.checked.length && r.test.eval (r.left start ws) != 0

def ready (acc : Frame) (ws : List Word) :=
  loadFields {acc with stopped := false} r.fields ws

def update (rs : Readers) (ws : List Word) (acc : Frame) :=
  if ws.length = r.checked.length then exec rs r.work (r.ready acc ws) else acc

def visit (e : Expr) (m : Mode) (rs : Readers) (f : Frame) (ws : List Word) : Frame :=
  let t := loadFields f (r.keys m) ws
  if ws.length = r.checked.length then exec rs (r.body e m) t else t

variable {r} {e : Expr} {start acc f : Frame} {v : Bool}

theorem initial (r : Rule) (start : Frame) :
    r.Tracks start (start.env r.valid != 0) start start.env start.sink :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl,rfl,fun _ _ => rfl⟩

theorem Tracks.ignore (h : r.Tracks start v acc f.env f.sink)
    {k : String} (hidden : k ∈ r.hidden) (other : k ≠ r.valid) (w : Word) :
    r.Tracks start v acc (f.write k w).env f.sink := by
  refine ⟨?_,?_,?_,h.words,?_⟩
  · rw [Frame.env_write,ite_eq_right (Ne.symm other),h.valid]
  · rw [Frame.env_write,ite_eq_right (Ne.symm other)]
    exact h.original
  · intro x ok
    have off : x ≠ k := fun eq => ok.1 (eq.symm ▸ hidden)
    rw [Frame.env_write,ite_eq_right off,h.fixed x ok]
  · intro x out
    have off : x ≠ k := fun eq => out (eq.symm ▸ hidden)
    rw [Frame.env_write,ite_eq_right off,h.rest x out]

theorem Tracks.reject (h : r.Tracks start v acc f.env f.sink) :
    r.Tracks start false acc (f.write r.valid 0).env f.sink := by
  refine ⟨by simp [Frame.env_write],by simp,?_,h.words,?_⟩
  · intro x ok
    have off : x ≠ r.valid := fun eq => ok.1 (by simp [hidden,eq])
    rw [Frame.env_write,ite_eq_right off,h.fixed x ok]
  · intro x out
    have off : x ≠ r.valid := fun eq => out (by simp [hidden,eq])
    rw [Frame.env_write,ite_eq_right off,h.rest x out]

theorem Tracks.load (h : r.Tracks start v acc f.env f.sink)
    (proof : r.Evidence e) (m : Mode) (ws : List Word) :
    r.Tracks start v acc (loadFields f (r.keys m) ws).env (loadFields f (r.keys m) ws).sink := by
  have valid : r.valid ∉ r.keys m := by
    have d := proof.distinct
    simp only [List.mem_append,not_or] at d
    unfold keys
    split
    · exact d.1.2
    · exact d.2
  have out (x : String) (unused : x ∉ r.hidden) : x ∉ r.keys m := by
    simp only [hidden,List.mem_cons,List.mem_append,not_or] at unused
    unfold keys
    split
    · exact unused.2.1.2
    · exact unused.2.2
  refine ⟨?_,?_,?_,(loadFacts ..).1.trans h.words,?_⟩
  · rw [loadOther _ _ _ valid,h.valid]
  · rw [loadOther _ _ _ valid]
    exact h.original
  · intro x ok
    rw [loadOther _ _ _ (out x ok.1),h.fixed x ok]
  · intro x unused
    rw [loadOther _ _ _ (out x unused),h.rest x unused]

private theorem Tracks.work (h : r.Tracks start v acc f.env f.sink)
    (proof : r.Evidence e) (rs : Readers) {ws : List Word}
    (count : ws.length = r.checked.length) (live : f.stopped = false) :
    let t := exec rs r.work (loadFields f r.fields ws)
    r.Tracks start v (r.update rs ws acc) t.env t.sink ∧
      t.cursors = f.cursors ∧ t.stopped = false := by
  let g := loadFields f r.fields ws
  have pre : r.Tracks start v acc g.env g.sink := h.load proof .process ws
  have active : g.stopped = false := (loadFacts ..).2.2.trans live
  have simulation : Agree r.privateSlots g.env (r.ready acc ws).env := by
    intro x visible
    by_cases field : x ∈ r.fields
    · exact loadSame _ _ _ field (count.trans proof.width) _
    · have out : x ∉ r.hidden :=
        fun inside => visible (List.mem_filter.mpr ⟨inside,by simp [field]⟩)
      unfold g ready
      rw [loadOther _ _ _ field,loadOther _ _ _ field]
      exact h.rest x out
  have control := loadFacts {acc with stopped := false} r.fields ws
  obtain ⟨sink,aligned,cursors⟩ := proof.privateLocals rs g (r.ready acc ws)
    (active.trans control.2.2.symm) (pre.words.trans control.1.symm) simulation
  refine ⟨?_,cursors.trans (loadFacts ..).2.1,liveAfter proof.closed active rs⟩
  rw [update,ite_eq_left count]
  have value := Block.env_eq r.valid r.work rs g proof.keeps
  refine ⟨?_,?_,?_,sink,?_⟩
  · rw [value,pre.valid]
  · rw [value]
    exact pre.original
  · intro x fixed
    rw [Block.env_eq _ _ _ _ fixed.2,pre.fixed x fixed]
  · exact fun x out => aligned x (fun inside => out (List.mem_filter.mp inside).1)

private theorem Tracks.test (h : r.Tracks start v acc f.env f.sink)
    (proof : r.Evidence e) (m : Mode) {ws : List Word}
    (count : ws.length = r.checked.length) :
    ((r.guardAt e m).eval (loadFields f (r.keys m) ws).env != 0) = r.bad start ws := by
  simp only [bad,count,beq_self_eq_true,Bool.true_and,guardAt,keys]
  apply congrArg (· != 0)
  split
  · exact (proof.mapped f start ws ⟨count,h.fixed⟩).trans
      (proof.mapped start start ws ⟨count,fun _ _ => rfl⟩).symm
  · exact (proof.mapped start f ws ⟨count,fun x fixed => (h.fixed x fixed).symm⟩).symm

theorem Evidence.offset (proof : r.Evidence e) (m : Mode) (rs : Readers)
    (f : Frame) (live : f.stopped = false) {k : String} (slot : k ∈ r.offsets)
    (ws : List Word) : (r.visit e m rs f ws).env k = f.env k := by
  have out := (proof.offsets k slot).1
  have hidden : k ∉ r.keys m := by
    simp only [List.mem_append,not_or] at out
    unfold keys
    split
    · exact out.1
    · exact out.2
  unfold visit
  dsimp only
  split
  · rw [proof.keep m rs _ ((loadFacts ..).2.2.trans live) slot]
    exact loadOther _ _ _ hidden
  · exact loadOther _ _ _ hidden

def tick {ι : Type} (r : Rule) (rs : Readers) (start : Frame) (m : Mode)
    (advance : ι → ι) (read : ι → List Word) :=
  Validation.step advance (fun i => r.bad start (read i)) (fun i => r.update rs (read i)) m

theorem Evidence.transfer (proof : r.Evidence e) (rs : Readers) (m : Mode)
    {ι : Type} (advance : ι → ι) (read : ι → List Word) (a : Validation.State ι Frame)
    (h : r.Tracks start a.valid a.value f.env f.sink) (live : f.stopped = false) :
    let out := r.visit e m rs f (read a.pos)
    let result := r.tick rs start m advance read a
    r.Tracks start result.1.valid result.1.value out.env out.sink ∧
      out.cursors = f.cursors ∧ out.stopped = result.2 := by
  let ws := read a.pos
  let t := loadFields f (r.keys m) ws
  have loaded : r.Tracks start a.valid a.value t.env t.sink := h.load proof m ws
  have cursor : t.cursors = f.cursors := (loadFacts ..).2.1
  have run : t.stopped = false := (loadFacts ..).2.2.trans live
  dsimp only [tick,Validation.step,visit]
  by_cases count : ws.length = r.checked.length
  · rw [ite_eq_left count,proof.action m rs t run,h.test proof m count]
    split
    · exact ⟨loaded.reject,cursor,rfl⟩
    · by_cases check : m = .check
      · rw [ite_eq_left check,ite_eq_left check]
        exact ⟨loaded,cursor,run⟩
      · rw [ite_eq_right check,ite_eq_right check]
        unfold t keys
        rw [ite_eq_right check]
        exact h.work proof rs count live
  · have bad : r.bad start (read a.pos) = false := by
      have short : (read a.pos).length ≠ r.checked.length := count
      simp [Rule.bad,beq_eq_false_iff_ne.mpr short]
    have no : r.update rs (read a.pos) a.value = a.value := ite_eq_right count
    rw [ite_eq_right count]
    simp only [bad,no,Bool.false_eq_true,and_false,ite_false,ite_self]
    exact ⟨loaded,cursor,run⟩

end Rule
end Lorenz.Stream.Fusion
