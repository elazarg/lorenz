import Lorenz.Stream.Sound

/-!
# Scratch for scans that emit only on exit

If every visit reaching the back edge emits nothing, at most one visit
can increase the peak. Updating an existing word needs no new slot.
This also covers an empty input, failed validation or later rewind.
A missing continuation lets counted repetition reserve at most one attempt.
-/
namespace Lorenz.Stream

/-- Counting one visit of every scan detects whether its body contains
any emissions, including those followed by a break or rewind. -/
private theorem noWrites (b : Block) (counts : Scan → Nat)
    (zero : b.priceAt false (fun _ => 1) = 0) : b.priceAt false counts = 0 := by
  induction b <;> simp_all [Block.priceAt]

/-- Can a path reaching the next statement emit? A missing path means
the block always breaks. A nested scan consumes its breaks, so even an
emission followed by an inner break can reach the outer continuation. -/
private def writes : Block → Option Bool
  | .step .stop => none
  | .step (.emit _) => some true
  | .scan _ b => some (b.priceAt false (fun _ => 1) != 0)
  | .skip | .step _ | .call _ => some false
  | .seq a b => (writes a).bind fun x => (writes b).map (x || ·)
  | .branch _ a b => Option.merge (· || ·) (writes a) (writes b)

private def Continues (p : Option Bool) (before after : Nat) : Prop :=
  ∃ x, p = some x ∧ (x = false → after ≤ before)

private theorem Continues.seq {a b : Option Bool} {i j k : Nat}
    (ha : Continues a i j) (hb : Continues b j k) :
    Continues (a.bind fun x => b.map (x || ·)) i k := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  refine ⟨x || y, rfl, fun quiet => ?_⟩
  obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp quiet
  exact Nat.le_trans (hy r) (hx l)

private theorem Continues.branch {a b : Option Bool} {i j : Nat}
    (h : Continues a i j ∨ Continues b i j) :
    Continues (Option.merge (· || ·) a b) i j := by
  cases a <;> cases b <;> simp_all [Continues, Option.merge]
  exact fun x y => h.elim (· x) (· y)

private theorem writes_ok (rs : Readers) (b : Block) (f : Frame) (k : Nat)
    (live : b.exits = true → ((b.code rs).run sem f k).1.stopped = false) :
    Continues (writes b) f.sink.high ((b.code rs).run sem f k).1.sink.high := by
  induction b generalizing f k with
  | skip | call => exact ⟨false,rfl,fun _ => Nat.le_refl _⟩
  | step a =>
    have peak := (Valid.step a f k).2
    cases a
    case stop => cases live rfl
    case emit => exact ⟨true,rfl,by simp⟩
    all_goals exact ⟨false,rfl,fun _ => peak⟩
  | scan s b =>
    refine ⟨_,rfl,fun quiet => ?_⟩
    have zero : b.priceAt false (fun _ => 1) = 0 := by simpa using quiet
    have peak := ((Block.scan s b).validFor rs (fun i => (readAt rs i).length)
      (fun _ => Nat.le_refl _) f k).2
    simpa only [Block.priceAt, noWrites b _ zero, Bool.false_eq_true, ite_false, Nat.add_zero,
      Nat.mul_zero] using peak
  | seq a b ha hb =>
    simp only [Block.exits, Block.code, Prog.run, Prog.thenRun, guardRunning_run] at live ⊢
    split at live
    · rename_i stop
      obtain ⟨enabled,halt⟩ := Bool.and_eq_true_iff.mp stop
      exact absurd (live (by simp [enabled])) (by simp [halt])
    · rename_i active
      rw [ite_eq_right active, writes]
      exact (ha f k (fun h => by simpa [h] using active)).seq
        (hb _ _ (fun h => live (by simp [h])))
  | branch g a b ha hb =>
    have sink := g.choose_sink rs f
    simp only [Block.exits, Block.code, Prog.run, Prog.thenRun, sem] at live ⊢
    rw [writes]
    apply Continues.branch
    cases h : g.choose rs f with
    | inl s =>
      rw [h] at live sink
      change s.sink = f.sink at sink
      rw [← sink]
      exact .inl (ha s _ (fun e => live (by simp [e])))
    | inr s =>
      rw [h] at live sink
      change s.sink = f.sink at sink
      rw [← sink]
      exact .inr (hb s _ (fun e => live (by simp [e])))

private theorem Valid.once {p : Code} {u c : Nat} {exits : Bool} (body : Valid p u c)
    (enabled : exits = true)
    (quiet : ∀ f k, (p.run sem f k).1.stopped = false → (p.run sem f k).1.sink.high ≤ f.sink.high)
    (n : Nat) : Valid (.loop n (guardRunning exits p)) (n*u) c := by
  intro f k
  refine ⟨((body.guarded exits).loop n f k).1, ?_⟩
  simp only [Prog.run]
  induction n generalizing f k with
  | zero => exact Nat.le_add_right ..
  | succ n ih =>
    cases start : f.stopped with
    | true =>
      rw [iter_stopped enabled start]
      exact Nat.le_add_right ..
    | false =>
      simp only [Prog.iter, Prog.thenRun, guardRunning_run, start, Bool.and_false,
        Bool.false_eq_true, ite_false]
      cases stop : (p.run sem f k).1.stopped with
      | true =>
        rw [iter_stopped enabled stop]
        exact (body f k).2
      | false => exact Nat.le_trans (ih _ _) (Nat.add_le_add_right (quiet f k stop) _)

/-- A template for pricing scratch only. Drop a scan multiplier when
every emission in its body requires an exit from this particular scan. -/
def Block.widthShape : Block → Block
  | .seq a b => .seq a.widthShape b.widthShape
  | .branch g a b => .branch g a.widthShape b.widthShape
  | .scan s b => if b.exits && !(writes b).getD false then b.widthShape else .scan s b.widthShape
  | b => b

theorem Block.validWidthShape (b : Block) (rs : Readers) (len : Nat → Nat)
    (h : ∀ i, (readAt rs i).length ≤ len i) :
    Valid (b.code rs) (b.priceAt true (Scan.allowance len))
      (b.widthShape.priceAt false (Scan.allowance len)) := by
  induction b with
  | skip => exact fun _ _ => ⟨.refl _, Nat.le_refl _⟩
  | step a => exact Valid.step a
  | call c => exact (Block.call c).validFor rs len h
  | seq a _ ha hb => exact ha.seq (hb.guarded a.exits)
  | branch g _ _ ha hb => exact Valid.branch rs g ha hb
  | scan s b ih =>
    have le := s.visits_allowance rs len h
    have visit := (Valid.step (.advance s)).seq ih
    rw [widthShape]
    split
    · rename_i eligible
      obtain ⟨enabled, silent⟩ := Bool.and_eq_true_iff.mp eligible
      have quiet (f : Frame) (k : Nat) :
          let r := ((b.code rs).run sem (s.advance f) ((Usage.tick s.stepCost).cells.remaining k)).1
          r.stopped = false → r.sink.high ≤ f.sink.high := by
        intro r live
        obtain ⟨q,eq,ok⟩ := writes_ok rs b (s.advance f) ((Usage.tick s.stepCost).cells.remaining k)
          (fun _ => live)
        have noWrite : q = false := by simpa [eq] using silent
        exact Nat.le_trans (ok noWrite) (Valid.step (.advance s) f k).2
      have loop := visit.once enabled quiet (s.visits rs)
      have full := loop.weaken (Nat.mul_le_mul_right _ le) (Nat.le_refl _)
      have valid := (Valid.step (.enter (s.inputs rs))).seq (full.seq (Valid.step .leave))
      simp only [Act.count, Nat.zero_add, Nat.add_zero] at valid
      exact valid
    · have loop := (visit.guarded b.exits).loop (s.visits rs)
      have full := loop.weaken (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)
      exact (Valid.step (.enter (s.inputs rs))).seq (full.seq (Valid.step .leave))

/-- A missing continuation proves more than silence. The first visit
stops, so time and scratch both require at most one visit. -/
private def once (n : Nat) (b : Block) : Nat :=
  if b.exits && (writes b).isNone then min n 1 else n

private theorem forced {b : Block} (exit : (writes b).isNone = true) (rs : Readers)
    (f : Frame) (k : Nat) : ((b.code rs).run sem f k).1.stopped = true := by
  apply Classical.byContradiction
  intro bad
  have live := Bool.eq_false_iff.mpr bad
  obtain ⟨_,eq,_⟩ := writes_ok rs b f k (fun _ => live)
  simp [eq] at exit

private theorem counted_run (b : Block) (rs : Readers) (n : Nat) (f : Frame) (k : Nat) :
    ((Block.scan (.times (once n b)) b).code rs).run sem f k =
      ((Block.scan (.times n) b).code rs).run sem f k := by
  unfold once
  split
  · rename_i test
    obtain ⟨enabled,exit⟩ := Bool.and_eq_true_iff.mp test
    cases n with
    | zero => rfl
    | succ n =>
      let p : Code := .seq (.prim (.step (.advance (.times 1)))) (b.code rs)
      let loop := (guardRunning b.exits p).run sem
      have stops (s : Frame) (u : Nat) : (loop s u).1.stopped = true := by
        simp only [loop, guardRunning_run]
        split
        · rename_i stopped
          exact (Bool.and_eq_true_iff.mp stopped).2
        · exact forced exit rs _ _
      have same (s : Frame) (u : Nat) : Prog.iter loop (n+1) s u = Prog.iter loop 1 s u := by
        simp only [Prog.iter, Prog.thenRun]
        rw [show Prog.iter loop n (loop s u).1 _ = _ from
          iter_stopped enabled (stops s u) p _ _]
      rw [Nat.min_eq_right (Nat.succ_pos _)]
      simp only [Block.code, Prog.run, Prog.thenRun, Scan.inputs, Scan.visits]
      have eq : ((guardRunning b.exits (.seq (.prim (.step (.advance (.times (n+1)))))
          (b.code rs))).run sem) = loop := by
        funext s u
        simp only [loop, guardRunning_run, p, Prog.run, Prog.thenRun, sem, Act.apply,
          Act.cost, Scan.stepCost]
        rfl
      rw [eq, same]
  · rfl

/-- Reuse the exit check before synthesizing the source quote. Only
the loop introduced for this count is shortened. Inner breaks still
belong to their own loop. -/
def Block.counted (key : String) (e : Scalar.Expr) (body : Block) : Block :=
  match Block.repeatWord key e body with
  | .scan (.times n) b => .scan (.times (once n b)) b
  | .seq init (.scan (.times n) b) => .seq init (.scan (.times (once n b)) b)
  | b => b

/-- The schedule preserves the complete frame and exact charge, even
for a computed zero, stale stop flag or nonempty enclosing cursor stack. -/
theorem Block.counted_eq (key : String) (e : Scalar.Expr) (body : Block)
    (rs : Readers) (f : Frame) (k : Nat) :
    ((Block.counted key e body).code rs).run sem f k =
      ((Block.repeatWord key e body).code rs).run sem f k := by
  unfold counted
  generalize repeatWord key e body = raw
  split
  · exact counted_run ..
  · rename_i init n b
    have eq := funext fun t => funext (counted_run b rs n t)
    rw [code, code]
    simp only [Prog.run, Prog.thenRun, guardRunning_run, eq]
  · rfl

end Lorenz.Stream
