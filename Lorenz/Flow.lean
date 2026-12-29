import Lorenz.Strength

/-!
# Symbolic transfer through products, sums and sequencing

A transfer may return several possible outputs for one input. The
interpreter divides an allowance across subterms and, for sequencing,
between the continuations of different outcomes. Running out of
allowance loses information but preserves every reachable exit.
-/
namespace Lorenz.Fact

abbrev Analysis := Nat → Flow

namespace Analysis

def allowance : Nat := 131072

/-- Divide the allowance in proportion to the symbolic weights. When
the expanded tree is larger than the budget, finish a small sibling
instead of losing its input or output to a long loop. If neither fits
in its half, give each an equal share. -/
private def share (left right fuel : Nat) :=
  if left + right ≤ fuel then fuel * left / (left + right)
  else if left ≤ fuel / 2 then left
  else fuel - min right (fuel - fuel/2)

/-- An atomic transfer, including an already proved public summary,
takes a single unit of the analysis allowance. -/
def single (f : Flow) : Analysis
  | 0 => forget
  | _+1 => f

def call (x : Analysis) : Analysis
  | 0 => forget
  | n+1 => x n

/-- Keep separate alternatives when joining them would lose a
tag, a sequence identity, or a reference to an input amount. -/
private def preserves : Mark → Mark → Bool
  | .inl a, .inl b | .inr a, .inr b => preserves a b
  | .inl _, _ | .inr _, _ => false
  | .words a p, m => (p.isNone || decide (m.origin = p)) && preserves a m.size
  | .pair a b, m => preserves a m.fst && preserves b m.snd
  | .atom a us, m =>
    (a.refs.isEmpty && us.all fun | .lit _ => true | _ => false) || m.entails (.atom a us)
  | .difference a b, m => m.entails (.difference a b)
  | _, _ => true

/-- Avoid starving the continuation when it fits once but would
receive less than its weight in each separate alternative. -/
private def prepare (right fuel : Nat) (ms : List Mark) :=
  if right ≤ fuel ∧ fuel < right * ms.length then
    let whole := Mark.shared ms true
    if ms.all (preserves · whole) then [whole] else ms
  else ms

private theorem prepare_ok {root y : Tree} {m : Mark} {ms : List Mark}
    (right fuel : Nat) (mem : m ∈ ms) (h : Holds root m y) :
    ∃ v ∈ prepare right fuel ms, Holds root v y := by
  simp only [prepare]
  split <;> try exact ⟨_,mem,h⟩
  split
  · exact ⟨_,List.mem_singleton_self _,Mark.shared_ok mem h⟩
  · exact ⟨_,mem,h⟩

/-- Divide a single allowance between the possible inputs to the
next operation. Sequencing and repeated visits use the same rule. -/
def across (body : Analysis) (weight fuel : Nat) (ms : List Mark) : List Mark :=
  let inputs := prepare weight fuel ms
  let pay := fuel / inputs.length
  if pay = 0 then [.unknown] else cap (inputs.flatMap fun j => cap (body pay j))

theorem across_sound {root x y : Tree} {m : Mark} {ms : List Mark} {body : Analysis}
    (ok : ∀ n, Describes (body n) x y) (weight fuel : Nat) (mem : m ∈ ms) (h : Holds root m x) :
    ∃ o ∈ across body weight fuel ms, Holds root o y := by
  simp only [across]
  split
  · exact ⟨.unknown, List.mem_singleton_self _, trivial⟩
  obtain ⟨t,mt,ht⟩ := prepare_ok weight fuel mem h
  obtain ⟨w,mw,hw⟩ := ok (fuel/(prepare weight fuel ms).length) root t ht
  obtain ⟨q,mq,hq⟩ := mem_cap mw hw
  exact mem_cap (List.mem_flatMap.mpr ⟨t,mt,mq⟩) hq

def seq (left right : Nat) (x y : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m =>
    let a := share left right n
    across y right (n-a) (cap (x a m))

def first (x : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m => cap ((cap (x n m.fst)).map fun y => .pair y m.snd)

def branch (left right : Nat) (x y : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m =>
    match m with
    | .inl a => cap (x n a)
    | .inr b => cap (y n b)
    | _ =>
      let a := share left right n
      cap (cap (x a .unknown) ++ cap (y (n - a) .unknown))

end Analysis

namespace Flow

def same : Flow := fun m => [m]
def swap : Flow := fun m => [.pair m.snd m.fst]
def unit : Flow := fun m => [.pair m (.known (.lit 0))]
def ununit : Flow := fun m => [m.fst]
def assoc : Flow := fun m => [.pair m.fst.fst (.pair m.fst.snd m.snd)]
def inl : Flow := fun m => [.inl m]
def inr : Flow := fun m => [.inr m]

def dist : Flow := fun m =>
  match m.fst with
  | .inl a => [.inl (.pair a m.snd)]
  | .inr b => [.inr (.pair b m.snd)]
  | _ => [.inl (.pair .unknown m.snd), .inr (.pair .unknown m.snd)]

end Flow

namespace Describes
variable {x y z c : Tree} {f g : Analysis}

theorem single {p : Flow} (h : Describes p x y) (fuel : Nat) :
    Describes (Analysis.single p fuel) x y := by
  cases fuel
  · exact forget_sound _ _
  · exact h

theorem call (h : ∀ n, Describes (f n) x y) (fuel : Nat) :
    Describes (Analysis.call f fuel) x y := by
  cases fuel
  · exact forget_sound _ _
  · exact h _

theorem seq (hx : ∀ n, Describes (f n) x y) (hy : ∀ n, Describes (g n) y z)
    (left right fuel : Nat) : Describes (Analysis.seq left right f g fuel) x z := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    let a := Analysis.share left right n
    obtain ⟨u,mem,ok⟩ := hx a root m hm
    obtain ⟨v,mv,hv⟩ := mem_cap mem ok
    exact Analysis.across_sound hy right (n-a) mv hv

theorem first (h : ∀ n, Describes (f n) x y) (c : Tree) (fuel : Nat) :
    Describes (Analysis.first f fuel) (.pair x c) (.pair y c) := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    obtain ⟨a,mem,ok⟩ := h n root m.fst hm.fst
    obtain ⟨b,mb,hb⟩ := mem_cap mem ok
    exact mem_cap (m := .pair b m.snd) (List.mem_map.mpr ⟨b,mb,rfl⟩) ⟨hb,hm.snd⟩

theorem branchLeft (h : ∀ n, Describes (f n) x y) (g : Analysis) (left right fuel : Nat) :
    Describes (Analysis.branch left right f g fuel) (.inl x) y := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    cases m with
    | inl a =>
      obtain ⟨b,mb,hb⟩ := h n root a hm
      exact mem_cap mb hb
    | unknown =>
      obtain ⟨b,mb,hb⟩ := h (Analysis.share left right n) root .unknown trivial
      obtain ⟨c,mc,hc⟩ := mem_cap mb hb
      exact mem_cap (List.mem_append_left _ mc) hc
    | _ => contradiction

theorem branchRight (h : ∀ n, Describes (g n) x y) (f : Analysis) (left right fuel : Nat) :
    Describes (Analysis.branch left right f g fuel) (.inr x) y := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    cases m with
    | inr a =>
      obtain ⟨b,mb,hb⟩ := h n root a hm
      exact mem_cap mb hb
    | unknown =>
      obtain ⟨b,mb,hb⟩ := h (n - Analysis.share left right n) root .unknown trivial
      obtain ⟨c,mc,hc⟩ := mem_cap mb hb
      exact mem_cap (List.mem_append_right _ mc) hc
    | _ => contradiction

theorem same (x : Tree) : Describes Flow.same x x :=
  fun _ m h => ⟨m,by simp [Flow.same],h⟩

theorem swap (x y : Tree) : Describes Flow.swap (.pair x y) (.pair y x) :=
  fun _ m h => ⟨.pair m.snd m.fst,by simp [Flow.swap],h.snd,h.fst⟩

theorem unit (x : Tree) : Describes Flow.unit x (.pair x (.atom 0)) :=
  fun _ m h => ⟨.pair m (.known (.lit 0)),by simp [Flow.unit],h,known_ok rfl⟩

theorem ununit (x : Tree) : Describes Flow.ununit (.pair x (.atom 0)) x :=
  fun _ m h => ⟨m.fst,by simp [Flow.ununit],h.fst⟩

theorem assoc (x y z : Tree) :
    Describes Flow.assoc (.pair (.pair x y) z) (.pair x (.pair y z)) :=
  fun _ m h => ⟨.pair m.fst.fst (.pair m.fst.snd m.snd),by simp [Flow.assoc],
    h.fst.fst,h.fst.snd,h.snd⟩

theorem inl (x : Tree) : Describes Flow.inl x (.inl x) :=
  fun _ m h => ⟨.inl m,by simp [Flow.inl],h⟩

theorem inr (x : Tree) : Describes Flow.inr x (.inr x) :=
  fun _ m h => ⟨.inr m,by simp [Flow.inr],h⟩

theorem distLeft (x c : Tree) :
    Describes Flow.dist (.pair (.inl x) c) (.inl (.pair x c)) := by
  intro root m h
  have left := h.fst
  cases hfst : m.fst <;> rw [hfst] at left
  case unknown =>
    exact ⟨.inl (.pair .unknown m.snd),by simp [Flow.dist,hfst],trivial,h.snd⟩
  case inl a => exact ⟨.inl (.pair a m.snd),by simp [Flow.dist,hfst],left,h.snd⟩
  all_goals contradiction

theorem distRight (x c : Tree) :
    Describes Flow.dist (.pair (.inr x) c) (.inr (.pair x c)) := by
  intro root m h
  have left := h.fst
  cases hfst : m.fst <;> rw [hfst] at left
  case unknown =>
    exact ⟨.inr (.pair .unknown m.snd),by simp [Flow.dist,hfst],trivial,h.snd⟩
  case inr a => exact ⟨.inr (.pair a m.snd),by simp [Flow.dist,hfst],left,h.snd⟩
  all_goals contradiction

end Describes

end Lorenz.Fact
