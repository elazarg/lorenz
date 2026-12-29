import Lorenz.Loan.Isolation

/-!
# Specializing loan schedules

The uniform public bound remains independent of the actual arguments.
At execution a loop only needs enough probes for its own source. This
removes padding without changing any register, reader or target word.
-/

namespace Lorenz.Loan

variable {len : Nat}

private theorem State.enter_size (s : State len) (c : Call) (src : Input) :
    (s.enter c).1.size src ≤ s.size (c.source src) := by
  cases src with
  | target => exact Nat.min_le_right ..
  | reader i =>
    simp only [State.enter, Scope.start, State.size, Call.source, List.getD, List.getElem?_map]
    cases c.readers[i]? with
    | none => exact Nat.zero_le _
    | some pair =>
      rcases pair with ⟨_,src⟩
      cases src with
      | target =>
        by_cases h : s.span ≤ len
        · simp [Subarray.size_eq, Array.toSubarray, Subarray.stop, Subarray.start, h]
        · simp [Subarray.size_eq, Array.toSubarray, Subarray.stop, Subarray.start, h]
          omega
      | reader => exact Nat.le_refl _

private theorem State.test_size (s : State len) (t : Test) :
    (s.test t).elim (fun u => u.size = s.size) (fun u => u.size = s.size) := by
  cases t <;> simp only [State.test] <;> split <;> rfl

private theorem State.visit_live {s u : State len} {l : Loop} (h : s.visit l = .inl u) :
    u.size = s.size ∧ u.cursor = s.cursor ∧ s.cursor.left ≠ 0 ∧ s.flow = .active := by
  unfold State.visit at h
  split at h
  · contradiction
  rename_i live
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at live
  cases hm : l.mode <;> simp only [hm] at h
    <;> (try split at h) <;> cases h <;> exact ⟨rfl,rfl,live⟩

private theorem State.visit_idle {s u : State len} {l : Loop} (h : s.visit l = .inr u) :
    u = s := by
  unfold State.visit at h
  split at h
  · cases h; rfl
  cases hm : l.mode <;> simp only [hm] at h <;> (try split at h) <;> cases h <;> rfl

private theorem State.advance_left (s : State len) (l : Loop) :
    (s.advance l).size = s.size ∧
      ((s.advance l).cursor.left ≤ s.cursor.left - 1 ∨ (s.advance l).flow ≠ .active) := by
  have tail (b : Bool) (n : Nat) : (if b then n else 0) ≤ n := by split <;> simp
  cases hs : l.src <;> cases hm : l.mode <;>
    simp only [State.advance, hs, hm, State.write]
  case' target.each =>
    by_cases h : s.cursor.pos < s.span <;> simp only [h, ite_true, ite_false]
  all_goals split <;> refine ⟨rfl, ?_⟩ <;> rename_i flow <;> simp [flow] <;> exact tail _ _

private theorem State.start_left (s : State len) (l : Loop) :
    (s.startLoop l).1.cursor.left ≤ l.limit.eval (s.size l.src) := by
  cases hm : l.mode <;> simp [State.startLoop, hm, Loop.limit, Bound.eval, Nat.div_le_self]
  · exact Nat.min_le_left ..
  · exact Nat.min_le_left ..
  · rename_i d _; cases d <;> exact Nat.le_refl _

private theorem Block.preserves_cursor (p : Block) (n : Nat) (s : State len) (k : Nat) :
    ((p.compile len n).run sem s k).1.cursor = s.cursor := by
  unfold compile
  induction p generalizing s k with
  | skip | loop => rfl
  | act a =>
    cases a <;> simp only [compileFor, Prog.run, sem, State.act, State.write]
    all_goals repeat' first | rfl | split
  | seq x y ix iy =>
    simp only [compileFor, Prog.run, Prog.thenRun, sem]
    split <;> simp only [Sum.elim_inl, Sum.elim_inr, iy, ix]
  | branch t _ _ a b =>
    cases t <;> simp only [compileFor, Prog.run, Prog.thenRun, sem, State.test] <;>
      split <;> simp only [Sum.elim_inl, Sum.elim_inr, a, b] <;> rfl
  | inlineCall c _ _ =>
    simp only [compileFor, Prog.run, Prog.thenRun, sem, State.leave]
    split <;> rfl
  | partition q =>
    rw [show (partition q).compileFor len (fun _ => n) = (partition q).compile len n from rfl,
      partition_run]
    rfl

private theorem Block.preserves_size (p : Block) (n : Nat) (s : State len) (k : Nat) :
    ((p.compile len n).run sem s k).1.size = s.size := by
  have h := p.isolated len n s k
  funext src
  cases src <;> simp [State.size, h.readers, h.span]

private def Refines {α : Type} (x y : α × Usage) : Prop :=
  x.1 = y.1 ∧ x.2.Le y.2

private theorem Refines.refl {α : Type} (x : α × Usage) : Refines x x := ⟨rfl, .refl _⟩

private theorem Refines.seq {α β : Type} {x y : α × Usage} {i j : Nat}
    {f g : α → Nat → β × Usage} (first : Refines x y)
    (rest : ∀ a b, Refines (f y.1 a) (g y.1 b)) :
    Refines (Prog.thenRun x f i) (Prog.thenRun y g j) := by
  simp only [Refines, Prog.thenRun, first.1]
  exact ⟨(rest _ _).1, Usage.seq_mono first.2 (rest _ _).2⟩

private theorem Refines.first {α β : Type} {x y : α × Usage} (h : Refines x y) (z : β) :
    Refines ((x.1,z), x.2) ((y.1,z), y.2) :=
  ⟨congrArg (fun v => (v,z)) h.1,h.2⟩

/-- P k is evidence that k probes suffice. At zero the remaining
iterations are identities with a nonnegative charge. -/
private theorem iter_refines {α : Type} (P : Nat → α → Prop)
    (x y : α → Nat → α × Usage)
    (step : ∀ k a i j, P (k+1) a → Refines (x a i) (y a j) ∧ P k (y a j).1)
    (endStep : ∀ a j, P 0 a → Refines (a, .zero) (y a j))
    (m n : Nat) (s : α) (i j : Nat) (le : m ≤ n) (enough : P m s) :
    Refines (Prog.iter x m s i) (Prog.iter y n s j) := by
  induction n generalizing m s i j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact .refl _
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨eq, cost⟩ := endStep s j enough
      simp only [Prog.iter, Prog.thenRun, ← eq]
      refine ⟨(ih 0 s i _ (Nat.zero_le _) enough).1, ?_⟩
      have h := Usage.seq_mono cost (ih 0 s i ((y s j).2.cells.remaining j)
        (Nat.zero_le _) enough).2
      simpa only [Prog.iter, Usage.zero_seq] using h
    | succ m =>
      obtain ⟨same, next⟩ := step m s i j enough
      exact same.seq fun a b => ih m _ a b (Nat.le_of_succ_le_succ le) next

private theorem partition_refines (q : Query) (s : State len) (m n i j : Nat)
    (enough : s.size q.src ≤ m) (le : m ≤ n) :
    Refines (((Block.partition q).compile len m).run sem s i)
      (((Block.partition q).compile len n).run sem s j) := by
  -- Repeated halving reaches a closed window even for an unsorted reader.
  let P (k : Nat) (p : State len × Window) := p.2.hi - p.2.lo < 2^k
  let probe := (Prog.prim (Op.probe (len := len) q)).run sem
  simp only [Block.compile, Block.compileFor, Prog.run]
  refine Refines.seq (.refl _) fun a b => ?_
  refine Refines.seq (iter_refines P probe probe ?_ ?_ _ _ _ _ _ (bits_mono le) ?_) ?_
  · rintro k ⟨u,w⟩ _ _ width
    refine ⟨.refl _, ?_⟩
    simp only [P, Nat.pow_succ] at width
    simp only [P, probe, Prog.run, sem, Window.step]
    split
    · split <;> dsimp only <;> omega
    · omega
  · rintro ⟨u,w⟩ _ width
    have bound : ¬w.lo < w.hi := by simp only [P, Nat.pow_zero] at width; omega
    exact ⟨by simp [probe, Prog.run, sem, Window.step, bound],
      Usage.tick_mono (Nat.zero_le _)⟩
  · change s.size q.src - 0 < 2^bits m
    by_cases z : m = 0
    · simp [bits, z] at *; omega
    · simpa [bits,z] using Nat.lt_of_le_of_lt enough Nat.lt_log2_self
  · intro _ _; exact .refl _

private def Covers (sizes : Input → Nat) (s : State len) := ∀ src, s.size src ≤ sizes src

private def Improves (len : Nat) (p : Block) (sizes : Input → Nat) (n : Nat) :=
  ∀ (s : State len) i j, Covers sizes s →
    Refines ((p.compileFor len sizes).run sem s i) ((p.compile len n).run sem s j)

private theorem loop_refines (l : Loop) (body : Block) (sizes : Input → Nat) (n : Nat)
    (le : sizes l.src ≤ n) (ih : Improves len body sizes n) :
    Improves len (.loop l body) sizes n := by
  intro s i j covered
  -- A failed visit is permanently idle. Otherwise the restored cursor
  -- must fit the remaining probes, including when a body exits early.
  let P (k : Nat) (t : State len) := ∀ u, t.visit l = .inl u →
    Covers sizes t ∧ t.cursor.left ≤ k
  let probe (p : Block.Program len) : Block.Program len :=
    .seq (.prim (.visit l)) (.branch (.seq p (.prim (.advance l))) .skip)
  let x := (probe (body.compileFor len sizes)).run sem
  let y := (probe (body.compile len n)).run sem
  have step : ∀ k t a b, P (k+1) t → Refines (x t a) (y t b) ∧ P k (y t b).1 := by
    intro k t a b enough
    cases h : t.visit l with
    | inr u =>
      obtain rfl := State.visit_idle h
      simp only [x, y, probe, Prog.run, Prog.thenRun, sem, h, Sum.elim_inr]
      exact ⟨.refl _, fun _ bad => by rw [h] at bad; contradiction⟩
    | inl u =>
      obtain ⟨size, cursor, _, _⟩ := State.visit_live h
      obtain ⟨ok, left⟩ := enough u h
      have bound : Covers sizes u := by unfold Covers; rw [size]; exact ok
      let v := ((body.compile len n).run sem u ((Usage.tick 1).cells.remaining b)).1
      have same := ih u ((Usage.tick 1).cells.remaining a) ((Usage.tick 1).cells.remaining b) bound
      simp only [x, y, probe, Prog.run, Prog.thenRun, sem, h, Sum.elim_inl]
      refine ⟨⟨by rw [same.1], Usage.seq_mono (.refl _) (Usage.seq_mono same.2 (.refl _))⟩, ?_⟩
      change P k (v.advance l)
      intro w live
      have active := (State.visit_live live).2.2.2
      obtain ⟨size', left'⟩ := v.advance_left l
      have span : v.size = u.size := body.preserves_size n _ _
      have pos : v.cursor = u.cursor := body.preserves_cursor n _ _
      refine ⟨by unfold Covers; rw [size', span]; exact bound, ?_⟩
      have hleft := left'.resolve_right (fun no => no active)
      rw [pos, cursor] at hleft
      omega
  have idle : ∀ t b, P 0 t → Refines (t, .zero) (y t b) := by
    intro t b done
    cases h : t.visit l with
    | inr u =>
      obtain rfl := State.visit_idle h
      simp only [y, probe, Prog.run, sem, Prog.thenRun, h, Sum.elim_inr, Usage.seq_zero,
        Usage.valid_tick]
      exact ⟨rfl, Usage.tick_mono (Nat.zero_le 1)⟩
    | inl u =>
      exact False.elim ((State.visit_live h).2.2.1 (Nat.eq_zero_of_le_zero (done _ h).2))
  have init : P (l.limit.eval (sizes l.src)) (s.startLoop l).1 := fun _ _ =>
    ⟨covered, Nat.le_trans (s.start_left l) (l.limit.mono (covered _))⟩
  simp only [Block.compile, Block.compileFor, Prog.run, sem]
  refine Refines.seq (.refl _) fun a b => ?_
  refine Refines.seq ((iter_refines P x y step idle _ _ _ a b (l.limit.mono le) init).first _) ?_
  intro _ _
  exact .refl _

private theorem improves (p : Block) (sizes : Input → Nat) (n : Nat)
    (le : ∀ src, sizes src ≤ n) : Improves len p sizes n := by
  induction p generalizing sizes with
  | skip | act => exact fun _ _ _ _ => .refl _
  | loop l b ih => exact loop_refines l b sizes n (le _) (ih sizes le)
  | partition q => exact fun s i j ok =>
      partition_refines q s (sizes q.src) n i j (ok _) (le _)
  | seq p q ih ik =>
    intro s i j ok
    simp only [Block.compile, Block.compileFor, Prog.run]
    refine Refines.seq (ih sizes le s i j ok) fun a b => ?_
    let t := ((p.compile len n).run sem s j).1
    have next : Covers sizes t := by
      unfold Covers t
      rw [p.preserves_size]
      exact ok
    refine Refines.seq (.refl _) fun c d => ?_
    simp only [sem]
    split
    · exact ik sizes le t c d next
    · exact .refl _
  | branch t p q ih ik =>
    intro s i j ok
    simp only [Block.compile, Block.compileFor, Prog.run]
    refine Refines.seq (.refl _) fun a b => ?_
    simp only [sem]
    have same := s.test_size t
    cases h : s.test t with
    | inl u =>
      rw [h, Sum.elim_inl] at same
      exact ih sizes le u a b (by unfold Covers; rw [same]; exact ok)
    | inr u =>
      rw [h, Sum.elim_inr] at same
      exact ik sizes le u a b (by unfold Covers; rw [same]; exact ok)
  | inlineCall c body ih =>
    intro s i j ok
    have next : Covers (fun src => sizes (c.source src)) (s.enter c).1 :=
      fun src => Nat.le_trans (s.enter_size c src) (ok _)
    simp only [Block.compile, Block.compileFor, Prog.run]
    refine Refines.seq (.refl _) fun a b => ?_
    refine Refines.seq ((ih _ (fun _ => le _) _ a b next).first _) ?_
    intro _ _
    exact .refl _

/-- Any array bounds between the visible lengths and a uniform n give the
same final state as n probes per scan, with no greater resource demand. -/
theorem Block.compileFor_refines (p : Block) (s : State len) (sizes : Input → Nat)
    (n k : Nat) (lo : ∀ src, s.size src ≤ sizes src) (hi : ∀ src, sizes src ≤ n) :
    let actual := (p.compileFor len sizes).run sem s k
    let padded := (p.compile len n).run sem s k
    actual.1 = padded.1 ∧ actual.2.Le padded.2 :=
  improves p sizes n hi s k k lo

/-- Execution preserves the complete padded state, including the return
word and hidden suffix, and cannot increase any component of its bill. -/
theorem Func.execute_refines (f : Func) (buf readers args) :
    let actual := f.execute buf readers args
    let padded := (f.body.compile buf.length (limit buf readers)).run sem (f.initial buf readers args) 0
    actual.1 = padded.1 ∧ actual.2.Le padded.2 :=
  f.body.compileFor_refines _ _ _ _ (fun _ => Nat.le_refl _) (f.initial_size buf readers args)

end Lorenz.Loan
