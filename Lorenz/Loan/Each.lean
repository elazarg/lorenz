import Lorenz.Loan.Program

/-!
# Stateful scans over an array

A per-visit proof relates the registers to a logical accumulator and
rules out early exits and other writes. A mutable scan also accounts
for the word written back. A read-only scan computes a left fold and
preserves every element, independently of the loop variable's final
value. Both theorems cover the cursor and fuel of the compiled program.
-/
namespace Lorenz.Loan.Each
open Scalar

variable {α : Type} {len : Nat}

def scan (step : α → Word → Word × α) : α → List Word → List Word
  | _, [] => []
  | a, x :: xs =>
    let (out, next) := step a x
    out :: scan step next xs

def loop (key : String) : Loop := ⟨.target, .each key false none⟩

def Visit (key : String) (body : Block) (step : α → Word → Word × α)
    (inv : Env → α → Prop) : Prop :=
  ∀ {n} (s : State n) a x k, s.flow = .active → inv s.env a →
    let t := ((body.compile n n).run sem (s.put key x) k).1
    t.flow = .active ∧ t.span = s.span ∧ t.cursor = s.cursor ∧ t.data = s.data ∧
    t.env key = (step a x).1 ∧ inv t.env (step a x).2

private def iteration (l : Loop) (body : Block) (len : Nat) : Block.Program len :=
  .seq (.prim (.visit l))
    (.branch (.seq (body.compile len len) (.prim (.advance l))) .skip)

private theorem read_head {s : State len} {pre xs : List Word} {x : Word}
    (data : s.data.toList = pre ++ x :: xs) (span : s.span = len) :
    s.read .target pre.length = x := by
  have lt : pre.length < s.data.toList.length := by simp [data]
  have size := s.data.length_toList
  have inside : pre.length < s.span := by omega
  have atIndex : s.data.toList[pre.length] = x := by
    simp [data, List.getElem_append_right]
  rw [Vector.getElem_toList] at atIndex
  unfold State.read
  rw [ite_eq_left inside]
  simp only [Vector.getD, Array.getD]
  rw [dite_eq_left (show pre.length < s.data.toArray.size by simpa using lt)]
  exact atIndex

private theorem run_iter {key : String} {body : Block} {step : α → Word → Word × α}
    {inv : Env → α → Prop} (ok : Visit key body step inv)
    (xs pre : List Word) (a : α) (s : State len) (k : Nat)
    (data : s.data.toList = pre ++ xs) (span : s.span = len)
    (active : s.flow = .active) (cursor : s.cursor = ⟨pre.length, xs.length⟩)
    (holds : inv s.env a) :
    (Prog.iter ((iteration (loop key) body len).run sem) xs.length s k).1.data.toList =
      pre ++ scan step a xs := by
  induction xs generalizing s pre a k with
  | nil => exact data
  | cons x xs ih =>
    have lt : pre.length < len := by
      have h := s.data.length_toList
      rw [data, List.length_append, List.length_cons] at h
      omega
    have enter : s.visit (loop key) = .inl (s.put key x) := by
      simp [State.visit, cursor, active, loop, State.size, span, lt, read_head data span]
    let t := ((body.compile len len).run sem (s.put key x) ((Usage.tick 1).cells.remaining k)).1
    obtain ⟨flow, width, pos, same, out, next⟩ := ok s a x ((Usage.tick 1).cells.remaining k) active holds
    change t.flow = _ at flow
    change t.span = _ at width
    change t.cursor = _ at pos
    change t.data = _ at same
    change t.env key = _ at out
    have update : t.advance (loop key) =
        { t with data := s.data.setIfInBounds pre.length (step a x).1,
                 cursor := ⟨pre.length+1, xs.length⟩, flow := .active } := by
      simp [State.advance, loop, State.write, pos, cursor, width, span, lt, out, flow, same]
    have one : ((iteration (loop key) body len).run sem s k).1 = t.advance (loop key) := by
      simp only [iteration, Prog.run, Prog.thenRun, sem, enter, Sum.elim]
      rfl
    simp only [List.length_cons, Prog.iter, Prog.thenRun, one, update, scan]
    rw [List.append_cons]
    apply ih
    · simp [Vector.toList_setIfInBounds, data, List.set_append_right, List.append_assoc]
    · exact width.trans span
    · rfl
    · simp
    · exact next

/-- The initialized vector is transformed exactly once from left to right. -/
theorem run {key : String} {body : Block} {step : α → Word → Word × α}
    {inv : Env → α → Prop} (ok : Visit key body step inv)
    (s : State len) (a : α) (k : Nat) (span : s.span = len)
    (active : s.flow = .active) (holds : inv s.env a) :
    (((Block.loop (loop key) body).compile len len).run sem s k).1.data.toList =
      scan step a s.data.toList := by
  let initial := (s.startLoop (loop key)).1
  have cur : initial.cursor = ⟨0, s.data.toList.length⟩ := by
    simp [initial, State.startLoop, loop, State.size, span]
  have h := run_iter ok s.data.toList [] a initial
    ((Usage.tick (loop key).setup).cells.remaining k) rfl span active cur holds
  rw [Vector.length_toList, List.nil_append] at h
  exact h

def readLoop (key : String) : Loop := ⟨.target, .readEach key false none⟩

/-- A read-only visit binds the current word and updates the accumulator.
The loop has no writeback obligation for the element variable. -/
def ReadVisit (key : String) (body : Block) (step : α → Word → α)
    (inv : Env → α → Prop) : Prop :=
  ∀ {n} (s : State n) a x k, s.flow = .active → inv s.env a →
    let t := ((body.compile n n).run sem (s.put key x) k).1
    t.flow = .active ∧ t.span = s.span ∧ t.cursor = s.cursor ∧ t.data = s.data ∧
    inv t.env (step a x)

private theorem read_iter {key : String} {body : Block} {step : α → Word → α}
    {inv : Env → α → Prop} (ok : ReadVisit key body step inv)
    (xs pre : List Word) (a : α) (s : State len) (k : Nat)
    (data : s.data.toList = pre ++ xs) (span : s.span = len)
    (active : s.flow = .active) (cursor : s.cursor = ⟨pre.length, xs.length⟩)
    (holds : inv s.env a) :
    let t := (Prog.iter ((iteration (readLoop key) body len).run sem) xs.length s k).1
    t.data = s.data ∧ inv t.env (xs.foldl step a) := by
  induction xs generalizing s pre a k with
  | nil => exact ⟨rfl,holds⟩
  | cons x xs ih =>
    have lt : pre.length < len := by
      have h := s.data.length_toList
      rw [data, List.length_append, List.length_cons] at h
      omega
    have enter : s.visit (readLoop key) = .inl (s.put key x) := by
      simp [State.visit, cursor, active, readLoop, State.size, span, lt, read_head data span]
    let t := ((body.compile len len).run sem (s.put key x) ((Usage.tick 1).cells.remaining k)).1
    obtain ⟨flow, width, pos, same, next⟩ := ok s a x ((Usage.tick 1).cells.remaining k) active holds
    change t.flow = _ at flow
    change t.cursor = _ at pos
    change t.data = _ at same
    have update : t.advance (readLoop key) =
        {t with cursor := ⟨pre.length+1, xs.length⟩, flow := .active} := by
      simp [State.advance, readLoop, pos, cursor, flow]
    have one : ((iteration (readLoop key) body len).run sem s k).1 = t.advance (readLoop key) := by
      simp only [iteration, Prog.run, Prog.thenRun, sem, enter, Sum.elim]
      rfl
    simp only [List.length_cons, Prog.iter, Prog.thenRun, one, update, List.foldl_cons]
    rw [← same]
    apply ih (pre ++ [x]) (step a x)
    · simp [same, data, List.append_assoc]
    · exact width.trans span
    · rfl
    · simp
    · exact next

/-- A complete left-to-right read-only scan implements a left fold. -/
theorem runRead {key : String} {body : Block} {step : α → Word → α}
    {inv : Env → α → Prop} (ok : ReadVisit key body step inv)
    (s : State len) (a : α) (k : Nat) (span : s.span = len)
    (active : s.flow = .active) (holds : inv s.env a) :
    let t := (((Block.loop (readLoop key) body).compile len len).run sem s k).1
    t.data = s.data ∧ inv t.env (s.data.toList.foldl step a) := by
  let initial := (s.startLoop (readLoop key)).1
  have cur : initial.cursor = ⟨0, s.data.toList.length⟩ := by
    simp [initial, State.startLoop, readLoop, State.size, span]
  have h := read_iter ok s.data.toList [] a initial
    ((Usage.tick (readLoop key).setup).cells.remaining k) rfl span active cur holds
  rw [Vector.length_toList] at h
  exact h

end Lorenz.Loan.Each
