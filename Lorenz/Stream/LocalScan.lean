import Lorenz.Stream.SlotPairs

/-!
# Independent names in successive reader scans

The frame is flat. Forget private loop slots outside a visit, then
relate them just after the cursor writes the next word. This works even
when one implementation reuses a spelling and the other does not.
The body must preserve cursor depth, including on a break. No scope
information from the parser is trusted.
-/
namespace Lorenz.Stream.Identity.LocalScan
open Scalar Loan.Alpha

/-- In the outer relation, shadow each private slot with the empty
marker. The final marker pair shadows these temporary pairs in turn.
The marker is ordinary data. The checker proves freshness below. -/
private def mask (left : Bool) : Block → Names → Names
  | .seq a b, ns | .branch _ a b, ns => mask left a (mask left b ns)
  | .scan (.each _ x) b, ns => (if left then (x,"") else ("",x)) :: mask left b ns
  | .scan _ b, ns => mask left b ns
  | _, ns => ns

def hide (a b : Block) (ns : Names) := ("","") :: mask true a (mask false b ns)

private def side (left : Bool) (i j : String) := if left then i else j

private def blocked (left : Bool) (x : String) : (ns : Names) → Check (PLift
    (∀ i j, Ref ns i j → side left i j = x → side (!left) i j = ""))
  | [] => failure
  | (a,b) :: ns => do
    visit
    if atSlot : side left a b = x then
      if marked : side (!left) a b = "" then
        return ⟨by
          intro i j h
          cases h with
          | here => exact fun _ => marked
          | tail l r _ =>
            intro eq
            cases left
            · exact (r (eq.trans atSlot.symm)).elim
            · exact (l (eq.trans atSlot.symm)).elim⟩
      else failure
    else
      let ⟨prev⟩ ← blocked left x ns
      return ⟨by
        intro i j h
        cases h with
        | here => exact fun eq => (atSlot eq).elim
        | tail _ _ h => exact prev _ _ h⟩

def Apart (ns : Names) (x y : String) : Prop :=
  ∀ i j, Ref ns i j → i ≠ x ∧ j ≠ y

def apart (ns : Names) (x y : String) : Check (PLift (Apart ns x y)) := do
  let ⟨mark⟩ ← lookup "" "" ns
  let ⟨l⟩ ← blocked true x ns
  let ⟨r⟩ ← blocked false y ns
  if fresh : x ≠ "" ∧ y ≠ "" then
    return ⟨by
      intro i j ref
      constructor
      · intro eq
        exact fresh.1 (eq.symm.trans ((ref.alias mark).mpr (l i j ref eq)))
      · intro eq
        exact fresh.2 (eq.symm.trans ((ref.alias mark).mp (r i j ref eq)))⟩
  else failure

private def Depth (p : Prog Op Frame Frame) :=
  ∀ f k, (p.run sem f k).1.cursors.length = f.cursors.length

private theorem Depth.seq {p q : Prog Op Frame Frame} (x : Depth p) (y : Depth q) :
    Depth (.seq p q) := by
  intro f k
  simp only [Prog.run,Prog.thenRun]
  exact (y _ _).trans (x _ _)

private theorem Depth.guard {p : Prog Op Frame Frame} (x : Depth p) (e : Bool) :
    Depth (guardRunning e p) := by
  intro f k
  rw [guardRunning_run]
  split
  · rfl
  · exact x _ _

private theorem Depth.loop {p : Prog Op Frame Frame} (x : Depth p) (n : Nat) :
    Depth (.loop n p) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact x.seq ih

private theorem advance (s : Scan) : Depth (.prim (.step (.advance s))) := by
  intro f k
  change (s.advance f).cursors.length = _
  cases h : f.cursors with
  | nil => simp [Scan.advance,h]
  | cons p ps =>
    cases s <;> simp only [Scan.advance,h] <;> first | rfl | exact congrArg List.length h | split <;> rfl

private theorem visitDepth (rs : Readers) (s : Scan) (b : Block)
    (h : Depth (b.code rs)) : Depth ((Block.scan s b).code rs) := by
  have loop := (((advance s).seq h).guard b.exits).loop (s.visits rs)
  intro f k
  rw [Block.code]
  simp only [Prog.run,Prog.thenRun,sem,Act.apply,List.length_tail]
  unfold Depth at loop
  simp only [Prog.run] at loop
  rw [loop]
  rfl

def Balanced (b : Block) : Prop := ∀ rs, Depth (b.code rs)

def balanced : (b : Block) → Check (PLift (Balanced b))
  | .skip | .call _ => return ⟨fun _ _ _ => rfl⟩
  | .step .leave | .step (.enter _) => failure
  | .step (.advance s) => return ⟨fun _ => advance s⟩
  | .step (.countDown x) => return ⟨by
      intro rs f k
      change ((Act.countDown x).apply f).cursors.length = _
      simp only [Act.apply]
      split <;> rfl⟩
  | .step (.update i x e y) => return ⟨by
      intro rs f k
      change ((Act.update i x e y).apply f).cursors.length = _
      simp only [Act.apply]
      split <;> rfl⟩
  | .step (.assign ..) | .step (.emit _) | .step (.finish _) | .step .stop =>
    return ⟨fun _ _ _ => rfl⟩
  | .seq a b => do
    visit
    let ⟨x⟩ ← balanced a
    let ⟨y⟩ ← balanced b
    return ⟨fun rs => (x rs).seq ((y rs).guard _)⟩
  | .branch g a b => do
    visit
    let ⟨x⟩ ← balanced a
    let ⟨y⟩ ← balanced b
    return ⟨by
      intro rs f k
      simp only [Block.code,Prog.run,Prog.thenRun,sem]
      cases g <;> simp only [Test.choose] <;> split <;>
        first | exact x rs _ _ | exact y rs _ _⟩
  | .scan s b => do
    visit
    let ⟨h⟩ ← balanced b
    return ⟨fun rs => visitDepth rs s b (h rs)⟩

variable {ns : Names} {x y : String}

private theorem extend {f g : Frame} (h : Related ns f g) (i : Nat) (live : f.cursors ≠ []) :
    Related ((x,y)::ns) ((Scan.each i x).advance f) ((Scan.each i y).advance g) := by
  cases c : f.cursors with
  | nil => contradiction
  | cons p rest =>
    simp [Scan.advance,← h.cursors,c]
    refine ⟨?_,h.sink,rfl,h.stopped⟩
    intro a b ref
    cases ref with
    | here => simp [Frame.env_write]
    | tail l r ref =>
      simp [Frame.env_write,l,r]
      exact h.env _ _ ref

private theorem forget {f g : Frame} (safe : Apart ns x y) (h : Related ((x,y)::ns) f g) :
    Related ns f g := by
  refine ⟨?_,h.sink,h.cursors,h.stopped⟩
  intro i j ref
  have ⟨l,r⟩ := safe _ _ ref
  exact h.env _ _ (.tail l r ref)

private def Live (ns : Names) (f g : Frame) := Related ns f g ∧ f.cursors ≠ []

private def Preserves (ns : Names) (p q : Prog Op Frame Frame) :=
  ∀ f g k j, Live ns f g → Live ns (p.run sem f k).1 (q.run sem g j).1

private theorem repeatVisits {p q : Prog Op Frame Frame} (h : Preserves ns p q)
    (e : Bool) (n : Nat) : Preserves ns (.loop n (guardRunning e p)) (.loop n (guardRunning e q)) := by
  induction n with
  | zero => exact fun _ _ _ _ prev => prev
  | succ n ih =>
    intro f g k j prev
    have done : Live ns ((guardRunning e p).run sem f k).1 ((guardRunning e q).run sem g j).1 := by
      rw [guardRunning_run,guardRunning_run,prev.1.stopped]
      split
      · exact prev
      · exact h _ _ _ _ prev
    exact ih _ _ _ _ done

theorem run {a b : Block} (i : Nat) (safe : Apart ns x y) (depth : Balanced a)
    (exits : a.exits = b.exits)
    (eq : ∀ rs f g k j, Related ((x,y)::ns) f g →
      Related ((x,y)::ns) ((a.code rs).run sem f k).1 ((b.code rs).run sem g j).1)
    (rs : Readers) (f g : Frame) (k j : Nat) (h : Related ns f g) :
    Related ns (((Block.scan (.each i x) a).code rs).run sem f k).1
      (((Block.scan (.each i y) b).code rs).run sem g j).1 := by
  have step : Preserves ns
      (.seq (.prim (.step (.advance (.each i x)))) (a.code rs))
      (.seq (.prim (.step (.advance (.each i y)))) (b.code rs)) := by
    intro l r u v prev
    refine ⟨forget safe (eq rs _ _ _ _ (extend prev.1 i prev.2)),?_⟩
    have sameDepth := ((advance (.each i x)).seq (depth rs)) l u
    intro empty
    rw [empty,List.length_nil] at sameDepth
    exact prev.2 (List.length_eq_zero_iff.mp sameDepth.symm)
  let enter := fun t => (Act.enter ((Scan.each i x).inputs rs)).apply t
  have start : Live ns (enter f) (enter g) :=
    ⟨⟨h.env,h.sink,congrArg (List.cons _) h.cursors,h.stopped⟩, List.cons_ne_nil _ _⟩
  have done := repeatVisits step b.exits ((Scan.each i x).visits rs)
    (enter f) (enter g) ((Usage.tick 1).cells.remaining k) ((Usage.tick 1).cells.remaining j) start
  rw [Block.code,Block.code,exits]
  exact ⟨done.1.env,done.1.sink,congrArg List.tail done.1.cursors,rfl⟩

end Lorenz.Stream.Identity.LocalScan
