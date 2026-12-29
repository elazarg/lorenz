import Lorenz.Plugin.Code
import Lorenz.Plugin.Scalar
import Lorenz.Stream.Sound

/-!
# Lowering a single-reader stream pass

Each lexical scan traverses the same immutable input. The interpreter
stores the unread suffix in the frame, while the plugin uses recursion
on that suffix. The simulation preserves every enclosing scan cursor.
-/
namespace Lorenz.Plugin

private def localSlot (slot : String → Option Nat) (name : String) : Except String Nat :=
  match slot name with
  | some i => .ok i
  | none => .error s!"missing stream plugin local '{name}'"

def lower (slot : String → Option Nat) : Stream.Block → Except String Code
  | .skip => .ok .skip
  | .step (.assign key e) => do return .set (← localSlot slot key) (← lowerExpr slot e)
  | .step (.emit e) => do return .emit (← lowerExpr slot e)
  | .step (.finish e) => do return .finish (← lowerExpr slot e)
  | .step _ => .error "stream plugin does not support explicit cursor operations"
  | .seq a b => do return .seq (← lower slot a) (← lower slot b)
  | .branch (.cond e) y n => do
    return .branch (← lowerExpr slot e) (← lower slot y) (← lower slot n)
  | .branch (.probe ..) _ _ => .error "stream plugin does not support indexed probes"
  | .scan (.each 0 key) b => do return .scan (← localSlot slot key) (← lower slot b)
  | .scan _ _ => .error "stream plugin scans require reader 0 and a single loop variable"

/-- Only mapped names are observable. Assignment to any of these names
must change precisely its corresponding WebAssembly local. -/
def Models (slot : String → Option Nat) (s : State) (f : Stream.Frame) : Prop :=
  s.sink = f.sink ∧ ∀ name i, slot name = some i → s.env i = f.env name

variable {slot : String → Option Nat}

private theorem lookup_others {x y : String} (ne : y ≠ x)
    (vars : List (String × Wasm.Word)) :
    List.lookup y (vars.filter (·.1 != x)) = vars.lookup y := by
  induction vars with
  | nil => rfl
  | cons p vs ih =>
    obtain ⟨k,v⟩ := p
    by_cases same : k = x
    · subst k
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih]
    · simp [List.lookup_cons,same,ih]

private theorem Models.write {s : State} {f : Stream.Frame} (h : Models slot s f)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    {name : String} {i : Nat} (atSlot : slot name = some i) (v : Wasm.Word) :
    Models slot (s.write i v) (f.write name v) := by
  refine ⟨h.1,?_⟩
  intro other j hj
  by_cases same : other = name
  · subst other
    have eq := Option.some.inj (hj.symm.trans atSlot)
    simp [Wasm.store,eq,Stream.Frame.write,Stream.Frame.env]
  · have diff : j ≠ i := by
      rintro rfl
      exact same (inj _ _ _ hj atSlot)
    simp [Wasm.store,diff,Stream.Frame.write,Stream.Frame.env,
      List.lookup_cons,beq_eq_false_iff_ne.mpr same,lookup_others same]
    exact h.2 _ _ hj

private def Simulates (slot : String → Option Nat) (xs : List Wasm.Word)
    (b : Stream.Block) (c : Code) : Prop :=
  ∀ (s : State) (f : Stream.Frame), Models slot s f → ∀ k,
    ∃ r, c.eval xs s = some r ∧ Models slot r ((b.code [xs]).run Stream.sem f k).1 ∧
      ((b.code [xs]).run Stream.sem f k).1.cursors = f.cursors

private def visit (xs : List Wasm.Word) (key : String) (b : Stream.Block) : Stream.Code :=
  .seq (.prim (.step (.advance (.each 0 key)))) (b.code [xs])

/-- The plugin consumes the suffix at the top of the source cursor stack.
The full reader remains available to any nested scan in the body. -/
private theorem visits_sound {xs : List Wasm.Word} {key : String} {i : Nat}
    {b : Stream.Block} {c : Code}
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (atSlot : slot key = some i) (body : Simulates slot xs b c)
    (rest : List Wasm.Word) (s : State) (f : Stream.Frame)
    (known : Models slot s f) (outer : List (List Wasm.Word × List Wasm.Word))
    (cursor : f.cursors = (rest,[]) :: outer) (k : Nat) :
    let out := (Prog.iter ((visit xs key b).run Stream.sem) rest.length f k).1
    ∃ r, visits i (c.eval xs) rest s = some r ∧ Models slot r out ∧
      out.cursors = ([],[]) :: outer := by
  induction rest generalizing s f k with
  | nil => exact ⟨s,rfl,known,cursor⟩
  | cons v vs ih =>
    let next := (Stream.Scan.each 0 key).advance f
    have advance : next = { f.write key v with cursors := (vs,[]) :: outer } := by
      simp [next,Stream.Scan.advance,cursor]
      rfl
    have ready : Models slot (s.write i v) next := by
      rw [advance]
      exact known.write inj atSlot v
    let step := (visit xs key b).run Stream.sem f k
    obtain ⟨t,run,ht,ct⟩ := body _ _ ready ((Usage.tick 1).cells.remaining k)
    have cur : step.1.cursors = (vs,[]) :: outer := by
      exact ct.trans (by rw [advance])
    obtain ⟨r,done,hr,cr⟩ := ih t step.1 ht cur (step.2.cells.remaining k)
    exact ⟨r, by rw [visits,run,Option.bind_some,done], hr, cr⟩

private theorem scan_sound {xs : List Wasm.Word} {key : String} {i : Nat}
    {b : Stream.Block} {c : Code}
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (atSlot : slot key = some i) (body : Simulates slot xs b c) :
    Simulates slot xs (.scan (.each 0 key) b) (.scan i c) := by
  intro s f known k
  let start := { f with cursors := (xs,[]) :: f.cursors }
  obtain ⟨r,run,hr,cr⟩ := visits_sound inj atSlot body xs s start known f.cursors rfl
    ((Usage.tick 1).cells.remaining k)
  refine ⟨r,run,hr,?_⟩
  exact congrArg List.tail cr

private theorem localSlot_ok {name : String} {i : Nat} (ok : localSlot slot name = .ok i) :
    slot name = some i := by
  unfold localSlot at ok
  split at ok <;> cases ok
  assumption

private theorem passed {α β : Type} {p : Except String α} {q : α → Except String β} {v : β}
    (ok : (p >>= q) = .ok v) : ∃ a, p = .ok a ∧ q a = .ok v := by
  cases p with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem simulates {b : Stream.Block} {code : Code} (ok : lower slot b = .ok code)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y) (xs : List Wasm.Word) :
    Simulates slot xs b code := by
  induction b generalizing code with
  | skip =>
    cases ok
    exact fun s _ h _ => ⟨s,rfl,h,rfl⟩
  | step a =>
    cases a <;> rw [lower] at ok
    case assign key e =>
      obtain ⟨i,hs,tail⟩ := passed ok
      obtain ⟨t,he,done⟩ := passed tail
      cases done
      intro s f known k
      refine ⟨s.write i (e.eval f.env),?_,known.write inj (localSlot_ok hs) _,rfl⟩
      rw [Code.eval,lowerExpr_sound he _ _ known.2]
      rfl
    case emit e | finish e =>
      obtain ⟨t,he,done⟩ := passed ok
      cases done
      intro s f known k
      rw [Code.eval,lowerExpr_sound he _ _ known.2,Option.map_some]
      refine ⟨_,rfl,⟨?_,known.2⟩,rfl⟩
      simp only [Stream.Block.code,Prog.run,Stream.sem,Stream.Act.apply,known.1]
    all_goals contradiction
  | seq a b ha hb =>
    rw [lower] at ok
    obtain ⟨p,hp,tail⟩ := passed ok
    obtain ⟨q,hq,done⟩ := passed tail
    cases done
    intro s f known k
    let step := (a.code [xs]).run Stream.sem f k
    obtain ⟨t,run,ht,ct⟩ := ha hp _ _ known k
    obtain ⟨r,finish,hr,cr⟩ := hb hq t step.1 ht (step.2.cells.remaining k)
    exact ⟨r,by rw [Code.eval,run,Option.bind_some,finish],hr,cr.trans ct⟩
  | branch g y n hy hn =>
    cases g with
    | probe => contradiction
    | cond e =>
      rw [lower] at ok
      obtain ⟨t,he,tail⟩ := passed ok
      obtain ⟨p,hp,tail⟩ := passed tail
      obtain ⟨q,hq,done⟩ := passed tail
      cases done
      intro s f known k
      simp only [Stream.Block.code,Prog.run,Prog.thenRun,Stream.sem,Stream.Test.choose,
        Code.eval,lowerExpr_sound he f.env s.env known.2,bind,Option.bind_some]
      by_cases zero : e.eval f.env = 0
      · simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,Sum.elim_inr]
        exact hn hq s f known _
      · simp only [bne_iff_ne.mpr zero,zero,ite_true,ite_false,Sum.elim_inl]
        exact hy hp s f known _
  | scan scan b ih =>
    cases scan with
    | each index key =>
      cases index with
      | zero =>
        rw [lower] at ok
        obtain ⟨i,hs,tail⟩ := passed ok
        obtain ⟨p,hp,done⟩ := passed tail
        cases done
        exact scan_sound inj (localSlot_ok hs) (ih hp)
      | succ _ => contradiction
    | zip | merge => contradiction

/-- Executing a successfully lowered block preserves the complete sink
and all mapped locals for every input and any initial source store allowance. -/
theorem lower_sound {b : Stream.Block} {code : Code} (ok : lower slot b = .ok code)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (xs : List Wasm.Word) (s : State) (f : Stream.Frame) (known : Models slot s f) (k : Nat) :
    ∃ r, code.eval xs s = some r ∧ Models slot r ((b.code [xs]).run Stream.sem f k).1 := by
  obtain ⟨r,run,hr,_⟩ := simulates ok inj xs s f known k
  exact ⟨r,run,hr⟩

end Lorenz.Plugin
