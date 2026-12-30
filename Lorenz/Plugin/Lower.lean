import Lorenz.Plugin.Price
import Lorenz.Plugin.Query
import Lorenz.Stream.Sound

/-!
# Lowering a stream pass

A loop's unread suffixes correspond to the top cursor of the source
frame. Counted and row loops leave both suffixes empty. A row loop
visits every complete record in one reader. The simulation preserves
enclosing cursors even across early exits. Queries and row loops share
private locals at or above the base, preserving all stream bindings
and reader lengths.
-/
namespace Lorenz.Plugin

private def localSlot (slot : String → Option Nat) (name : String) : Except String Nat :=
  match slot name with
  | some i => .ok i
  | none => .error s!"missing stream plugin local '{name}'"

/-- A stream assignment must leave the length and grant prefix intact. -/
private def destination (slot : String → Option Nat) (readers : Nat) (name : String) :
    Except String Nat := do
  let i ← localSlot slot name
  if readers + 4 ≤ i then return i
  else throw s!"read-only stream plugin local '{name}'"

/-- A row loop inspects the length alone. Its private cursor samples
the quotient once, so the body can reuse the temporary at `base`. -/
private def rowLoop (base reader stride limit : Nat) (body : Code) : Code :=
  let count := Price.rowsAt (lenSlot reader) stride
  let cap := min limit (2^32 - 1) / stride
  .seq (.set base count) (.loop (.down cap base) body)

private def lowerScan (slot : String → Option Nat) (base readers : Nat) (capacity : Nat → Nat) :
    Stream.Scan → Except String (Code → Code)
  | .times n => .ok (Code.loop (.times n))
  | .rows i d =>
    if i < readers ∧ 0 < d ∧ d < 2^32 then .ok (rowLoop base i d (capacity i))
    else .error "row scan needs a reader in range and a positive 32-bit stride"
  | .each reader x => do return Code.loop (.each reader (← destination slot readers x))
  | .zip a b x y => do
    return Code.loop (.zip a b (← destination slot readers x) (← destination slot readers y))
  | .merge a b x y prefer item => do
    return Code.loop (.merge a b (← localSlot slot x) (← localSlot slot y)
      (← lowerExpr slot prefer) (← destination slot readers item))

def lower (slot : String → Option Nat) (base readers : Nat) (capacity : Nat → Nat) : Stream.Block → Except String Code
  | .skip => .ok .skip
  | .call c => do
    if c.reader < readers then
      let i ← destination slot readers c.dest
      let q ← Query.lower slot base c.reader c.func c.args (capacity c.reader)
      return .seq q.1 (.set i (.get q.2.1))
    else throw "stream query reader out of range"
  | .step .stop => .ok .stop
  | .step (.countDown key) => do
    let i ← destination slot readers key
    return .branch (.get i) (.set i (.bin .sub (.get i) (.const 1))) .stop
  | .step (.assign key e) => do return .set (← destination slot readers key) (← lowerExpr slot e)
  | .step (.emit e) => do return .emit (← lowerExpr slot e)
  | .step (.finish e) => do return .finish (← lowerExpr slot e)
  | .step (.update index old value hit) => do
    return .update (← lowerExpr slot index) (← destination slot readers old)
      (some (← lowerExpr slot value)) (← destination slot readers hit)
  | .step _ => .error "stream plugin does not support explicit cursor operations"
  | .seq a b => do return .seq (← lower slot base readers capacity a) (← lower slot base readers capacity b)
  | .branch (.cond e) y n => do
    return .branch (← lowerExpr slot e) (← lower slot base readers capacity y) (← lower slot base readers capacity n)
  | .branch .running _ _ => .error "stream plugin does not support explicit running tests"
  | .branch (.probe reader e key) y n => do
    return .probe reader (← destination slot readers key) (← lowerExpr slot e)
      (← lower slot base readers capacity y) (← lower slot base readers capacity n)
  | .scan scan b => do
    let wrap ← lowerScan slot base readers capacity scan
    return wrap (← lower slot base readers capacity b)

/-- Only mapped names are observable. Assignment to any of these names
must change precisely its corresponding WebAssembly local. -/
def Models (slot : String → Option Nat) (s : State) (f : Stream.Frame) : Prop :=
  s.sink = f.sink ∧ (∀ name i, slot name = some i → s.env i = f.env name) ∧
    s.stopped = f.stopped

variable {slot : String → Option Nat} {base readers : Nat} {capacity : Nat → Nat}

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
  refine ⟨h.1,?_,h.2.2⟩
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
    exact h.2.1 _ _ hj

private theorem length_lt {i : Nat} (h : i < readers) : lenSlot i < readers + 4 := by
  cases i <;> simp only [lenSlot] <;> omega

/-- Every query receives the actual length even after prior assignments,
scan advances and other queries have changed the local environment.
Packaging the relation as a proposition keeps cursor-only changes
definitionally invisible. -/
private structure WithLengths (readers : Nat) (rs : Stream.Readers) (s : State)
    (matchesFrame : Prop) : Prop where
  model : matchesFrame
  lengths : ∀ i, i < readers → (s.env (lenSlot i)).toNat = (Stream.readAt rs i).length

private abbrev Matched (slot : String → Option Nat) (readers : Nat) (rs : Stream.Readers)
    (s : State) (f : Stream.Frame) := WithLengths readers rs s (Models slot s f)

private theorem Matched.write {rs : Stream.Readers} {s : State} {f : Stream.Frame}
    (h : Matched slot readers rs s f)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    {name : String} {i : Nat} (dest : slot name = some i ∧ readers + 4 ≤ i) (v : Wasm.Word) :
    Matched slot readers rs (s.write i v) (f.write name v) := by
  refine ⟨h.model.write inj dest.1 v,?_⟩
  intro j hj
  have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (length_lt hj) dest.2)
  simp only [State.write_env,Wasm.store,ite_eq_right ne,h.lengths j hj]

/-- No binding or reader length can observe the temporary shared by
a row loop and nested work. -/
private theorem Matched.scratch {rs : Stream.Readers} {s : State} {f : Stream.Frame}
    (h : Matched slot readers rs s f)
    (bound : ∀ x i, slot x = some i → i < base) (room : readers + 4 ≤ base)
    (w : Wasm.Word) : Matched slot readers rs (s.write base w) f := by
  refine ⟨⟨h.model.1,?_,h.model.2.2⟩,?_⟩
  · intro name i atSlot
    rw [State.write_env,Wasm.store,ite_eq_right (Nat.ne_of_lt (bound name i atSlot))]
    exact h.model.2.1 name i atSlot
  · intro j hj
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (length_lt hj) room)
    rw [State.write_env,Wasm.store,ite_eq_right ne,h.lengths j hj]

private theorem Matched.flag {rs : Stream.Readers} {s : State} {f : Stream.Frame}
    (h : Matched slot readers rs s f) (b : Bool) :
    Matched slot readers rs {s with stopped := b} {f with stopped := b} :=
  ⟨⟨h.model.1,h.model.2.1,rfl⟩,h.lengths⟩

private def Simulates (slot : String → Option Nat) (readers : Nat) (rs : Stream.Readers)
    (b : Stream.Block) (c : Code) : Prop :=
  ∀ (s : State) (f : Stream.Frame), Matched slot readers rs s f → ∀ k, s.stopped = false →
    ∃ r, c.eval rs s = some r ∧ Matched slot readers rs r ((b.code rs).run Stream.sem f k).1 ∧
      ((b.code rs).run Stream.sem f k).1.cursors = f.cursors ∧
      (r.stopped = true → b.exits = true)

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

private theorem destination_ok {name : String} {i : Nat}
    (ok : destination slot readers name = .ok i) :
    slot name = some i ∧ readers + 4 ≤ i := by
  unfold destination at ok
  obtain ⟨j,hj,done⟩ := passed ok
  split at done
  · cases done
    exact ⟨localSlot_ok hj,by assumption⟩
  contradiction

/-- Both machines start from the same inputs. Each advance selects
the same heads and leaves the same unread suffixes. -/
private structure Traverses (slot : String → Option Nat) (readers : Nat)
    (scan : Stream.Scan) (t : Traversal) : Prop where
  inputs : ∀ rs, t.inputs rs = scan.inputs rs
  advance : ∀ {rs : Stream.Readers} (remaining : Nat) (rest : Tails) (outer : List Tails)
    (s : State) (f : Stream.Frame), Matched slot readers rs s f → f.cursors = rest :: outer →
    ∃ next u, t.advance rest s remaining = some (next,u) ∧
      Matched slot readers rs u (scan.advance f) ∧
      (scan.advance f).cursors = next :: outer ∧ u.stopped = s.stopped

/-- Fuel agrees at loop entry, after any hidden initialization. A
countdown reads this slot once. Its later updates need only preserve
the ordinary simulation relation in `Traverses.advance`. -/
private def Ready (slot : String → Option Nat) (readers : Nat) (rs : Stream.Readers)
    (scan : Stream.Scan) (wrap : Code → Code) : Prop :=
  ∃ t, Traverses slot readers scan t ∧
    ∀ s f, Matched slot readers rs s f → s.stopped = false →
      ∃ u, Matched slot readers rs u f ∧ u.stopped = false ∧ t.fuel rs u = scan.visits rs ∧
        ∀ c, (wrap c).eval rs s = (Code.loop t c).eval rs u

private theorem Ready.direct {rs : Stream.Readers} {scan : Stream.Scan} {t : Traversal}
    (fuel : ∀ s, t.fuel rs s = scan.visits rs) (correct : Traverses slot readers scan t) :
    Ready slot readers rs scan (Code.loop t) :=
  ⟨t,correct,fun s _ h active => ⟨s,h,active,fuel s,fun _ => rfl⟩⟩

private theorem Ready.rows {i d limit : Nat} {rs : Stream.Readers}
    (bound : ∀ x j, slot x = some j → j < base) (room : readers + 4 ≤ base)
    (reader : i < readers)
    (fits : (Stream.readAt rs i).length ≤ limit) :
    Ready slot readers rs (.rows i d) (rowLoop base i d limit) := by
  let cap := min limit (2^32 - 1) / d
  refine ⟨.down cap base,⟨fun _ => rfl,?_⟩,?_⟩
  · intro _ remaining rest outer s f known cursor
    rw [Stream.Scan.advance_rows]
    exact ⟨rest,_,rfl,known.scratch bound room _,cursor,rfl⟩
  intro s f known running
  obtain ⟨count,ev,quotient⟩ := Price.rowsAt_eval s.env (lenSlot i) d
  rw [known.lengths i reader] at quotient
  have word : (Stream.readAt rs i).length < 2^32 := by
    rw [← known.lengths i reader]
    exact (s.env (lenSlot i)).isLt
  have enough : count.toNat ≤ cap := by
    rw [quotient]
    exact Nat.div_le_div_right (Nat.le_min.mpr ⟨fits,by omega⟩)
  refine ⟨s.write base count,known.scratch bound room count,running,?_,?_⟩
  · simp only [Traversal.fuel,Traversal.clamp,Traversal.visits,Traversal.count,
      State.write_env,Wasm.store,ite_true,Stream.Scan.visits]
    rw [Nat.min_eq_right enough,quotient]
  · intro c
    have active : (s.write base count).stopped = false := running
    simp only [rowLoop,cap,Code.eval,ev,Option.map_some,Option.bind_some,active,
      Bool.false_eq_true,ite_false]

private theorem lowerScan_sound {scan : Stream.Scan} {wrap : Code → Code}
    (ok : lowerScan slot base readers capacity scan = .ok wrap)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (bound : ∀ x i, slot x = some i → i < base) (room : readers + 4 ≤ base)
    (rs : Stream.Readers) (fits : ∀ i, (Stream.readAt rs i).length ≤ capacity i) :
    Ready slot readers rs scan wrap := by
  cases scan with
  | rows i d =>
    rw [lowerScan] at ok
    split at ok
    · rename_i valid
      cases ok
      exact Ready.rows bound room valid.1 (fits i)
    contradiction
  | times n =>
    cases ok
    refine Ready.direct (fun _ => rfl) ⟨fun _ => rfl,?_⟩
    rintro _ _ ⟨l,r⟩ outer s f known cursor
    simp only [Stream.Scan.advance,cursor,Traversal.advance]
    exact ⟨_,_,rfl,known,cursor,rfl⟩
  | each reader key =>
    rw [lowerScan] at ok
    obtain ⟨i,hi,done⟩ := passed ok
    cases done
    refine Ready.direct (fun _ => rfl) ⟨fun _ => rfl,?_⟩
    rintro _ _ ⟨l,r⟩ outer s f known cursor
    simp only [Stream.Scan.advance,cursor,Traversal.advance]
    exact ⟨_,_,rfl,known.write inj (destination_ok hi) _,rfl,rfl⟩
  | zip a b x y =>
    rw [lowerScan] at ok
    obtain ⟨i,hi,tail⟩ := passed ok
    obtain ⟨j,hj,done⟩ := passed tail
    cases done
    refine Ready.direct (fun _ => rfl) ⟨fun _ => rfl,?_⟩
    rintro _ _ ⟨l,r⟩ outer s f known cursor
    simp only [Stream.Scan.advance,cursor,Traversal.advance]
    exact ⟨_,_,rfl,(known.write inj (destination_ok hi) _).write inj (destination_ok hj) _,rfl,rfl⟩
  | merge a b x y prefer item =>
    rw [lowerScan] at ok
    obtain ⟨i,hi,tail⟩ := passed ok
    obtain ⟨j,hj,tail⟩ := passed tail
    obtain ⟨e,he,tail⟩ := passed tail
    obtain ⟨z,hz,done⟩ := passed tail
    cases done
    refine Ready.direct (fun _ => rfl) ⟨fun _ => rfl,?_⟩
    rintro _ _ ⟨l,r⟩ outer s f known cursor
    -- The head bindings affect the comparison alone. Write the selected
    -- item into the original frame, even when names coincide.
    have left := known.model.write inj (localSlot_ok hi) (l.headD 0)
    have heads := left.write inj (localSlot_ok hj) (r.headD 0)
    have compare := lowerExpr_sound he _ _ heads.2.1
    simp only [State.write_env] at compare
    simp only [Stream.Scan.advance,cursor,Traversal.advance]
    cases r.isEmpty
    · cases l.isEmpty
      · by_cases zero : prefer.eval ((f.write x (l.headD 0)).write y (r.headD 0)).env = 0 <;>
          simp only [compare,bind,Option.bind_some,Bool.false_eq_true,ite_false,
            Bool.not_false,Bool.true_and,Bool.false_or,bne_iff_ne,zero,ne_eq,not_true_eq_false,
            not_false_eq_true,ite_true] <;>
          exact ⟨_,_,rfl,known.write inj (destination_ok hz) _,rfl,rfl⟩
      · exact ⟨_,_,rfl,known.write inj (destination_ok hz) _,rfl,rfl⟩
    · exact ⟨_,_,rfl,known.write inj (destination_ok hz) _,rfl,rfl⟩

private def visit (rs : Stream.Readers) (scan : Stream.Scan) (b : Stream.Block) : Stream.Code :=
  .seq (.prim (.step (.advance scan))) (b.code rs)

/-- On an early exit the remaining guarded source steps leave the frame
unchanged. The plugin drops the unread suffixes and clears the flag as the
source will do when leaving this scan. All enclosing cursors survive. -/
private theorem visits_sound {rs : Stream.Readers} {scan : Stream.Scan} {t : Traversal}
    {b : Stream.Block} {c : Code}
    (correct : Traverses slot readers scan t) (body : Simulates slot readers rs b c)
    (n : Nat) (rest : Tails) (s : State) (f : Stream.Frame)
    (known : Matched slot readers rs s f) (running : s.stopped = false)
    (outer : List Tails) (cursor : f.cursors = rest :: outer) (k : Nat) :
    let step := Stream.guardRunning b.exits (visit rs scan b)
    let out := (Prog.iter (step.run Stream.sem) n f k).1
    ∃ r, visits t (c.eval rs) n rest s = some r ∧
      Matched slot readers rs r {out with stopped := false} ∧
      out.cursors.tail = outer ∧ r.stopped = false := by
  induction n generalizing rest s f k with
  | zero =>
    exact ⟨s,rfl,⟨⟨known.model.1,known.model.2.1,running⟩,known.lengths⟩,
      congrArg List.tail cursor,running⟩
  | succ n ih =>
    obtain ⟨next,u,advance,ready,progress,stable⟩ := correct.advance n rest outer s f known cursor
    let step := (visit rs scan b).run Stream.sem f k
    obtain ⟨v,run,hv,cv,exit⟩ := body u (scan.advance f) ready
      ((Usage.tick scan.stepCost).cells.remaining k) (stable.trans running)
    have cur : step.1.cursors = next :: outer := cv.trans progress
    have active := known.model.2.2.symm.trans running
    simp only [Prog.iter,Prog.thenRun,Stream.guardRunning_run,active,
      Bool.and_false,Bool.false_eq_true,ite_false,visits,advance,run,bind,Option.bind_some]
    cases stop : v.stopped with
    | false => exact ih next v step.1 hv stop cur (step.2.cells.remaining k)
    | true =>
      have halted : step.1.stopped = true := hv.model.2.2.symm.trans stop
      rw [Stream.iter_stopped (exit stop) halted]
      exact ⟨_,rfl,hv.flag false,congrArg List.tail cur,rfl⟩

private theorem scan_sound {rs : Stream.Readers} {scan : Stream.Scan} {wrap : Code → Code}
    {b : Stream.Block} {c : Code}
    (ready : Ready slot readers rs scan wrap) (body : Simulates slot readers rs b c) :
    Simulates slot readers rs (.scan scan b) (wrap c) := by
  intro s f known k running
  obtain ⟨t,correct,startLoop⟩ := ready
  obtain ⟨u,matched,live,fuel,runLoop⟩ := startLoop s f known running
  let input := scan.inputs rs
  let start := { f with cursors := input :: f.cursors }
  obtain ⟨r,run,hr,cr,active⟩ := visits_sound correct body (scan.visits rs) input u start matched
    live f.cursors rfl ((Usage.tick 1).cells.remaining k)
  refine ⟨r,?_,hr,cr,by simp [active]⟩
  rw [runLoop,Code.eval,correct.inputs rs,fuel]
  exact run

private theorem simulates {b : Stream.Block} {code : Code}
    (ok : lower slot base readers capacity b = .ok code)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (bound : ∀ x i, slot x = some i → i < base) (room : readers + 4 ≤ base)
    (rs : Stream.Readers) (fits : ∀ i, (Stream.readAt rs i).length ≤ capacity i) :
    Simulates slot readers rs b code := by
  induction b generalizing code with
  | skip =>
    cases ok
    exact fun s _ h _ active => ⟨s,rfl,h,rfl,by simp [active]⟩
  | call c =>
    rw [lower] at ok
    split at ok
    · rename_i reader
      obtain ⟨i,hi,tail⟩ := passed ok
      obtain ⟨⟨p,result,limit⟩,hp,done⟩ := passed tail
      cases done
      intro s f known k active
      obtain ⟨t,run,sink,live,same,value⟩ := Query.correct hp rs s f.env active
        known.model.2.1 bound (Nat.lt_of_lt_of_le (length_lt reader) room) (known.lengths _ reader) (fits _)
      have preserved : Matched slot readers rs t f := by
        refine ⟨⟨sink.trans known.model.1,?_,live.trans (active.symm.trans known.model.2.2)⟩,?_⟩
        · intro x j hj
          exact (same j (bound x j hj)).trans (known.model.2.1 x j hj)
        · intro j hj
          rw [same _ (Nat.lt_of_lt_of_le (length_lt hj) room),known.lengths j hj]
      simp only [Stream.Block.code,Prog.run,Stream.sem,Stream.ReadCall.apply,Code.eval,run,
        Option.bind_some,live,Bool.false_eq_true,ite_false,Wasm.Expr.eval,value,Option.map_some]
      exact ⟨_,rfl,preserved.write inj (destination_ok hi) _,rfl,by simp [State.write,live]⟩
    contradiction
  | step a =>
    cases a <;> rw [lower] at ok
    case stop =>
      cases ok
      intro s f known k _
      exact ⟨{s with stopped := true},rfl,known.flag true,rfl,fun _ => rfl⟩
    case countDown key =>
      obtain ⟨i,hs,done⟩ := passed ok
      cases done
      intro s f known k _
      have atSlot := destination_ok hs
      simp only [Stream.Block.code,Prog.run,Stream.sem,Stream.Act.apply,Code.eval,
        Wasm.Expr.eval,known.model.2.1 key i atSlot.1,bind,Option.bind_some,
        Wasm.Bin.apply,Option.map_some]
      split
      · exact ⟨_,rfl,known.flag true,rfl,fun _ => rfl⟩
      · exact ⟨_,rfl,known.write inj atSlot _,rfl,fun _ => rfl⟩
    case assign key e =>
      obtain ⟨i,hs,tail⟩ := passed ok
      obtain ⟨t,he,done⟩ := passed tail
      cases done
      intro s f known k active
      refine ⟨s.write i (e.eval f.env),?_,known.write inj (destination_ok hs) _,rfl,?_⟩
      · rw [Code.eval,lowerExpr_sound he _ _ known.model.2.1]
        rfl
      · simp [State.write,active]
    case emit e | finish e =>
      obtain ⟨t,he,done⟩ := passed ok
      cases done
      intro s f known k active
      rw [Code.eval,lowerExpr_sound he _ _ known.model.2.1,Option.map_some]
      refine ⟨_,rfl,⟨⟨?_,known.model.2⟩,known.lengths⟩,rfl,by simp [active]⟩
      simp only [Stream.Block.code,Prog.run,Stream.sem,Stream.Act.apply,known.model.1]
    case update index old value hit =>
      obtain ⟨i,hi,tail⟩ := passed ok
      obtain ⟨x,hx,tail⟩ := passed tail
      obtain ⟨e,he,tail⟩ := passed tail
      obtain ⟨y,hy,done⟩ := passed tail
      cases done
      intro s f known k active
      simp only [Stream.Block.code,Prog.run,Stream.sem,Stream.Act.apply,Code.eval,
        lowerExpr_sound hi f.env s.env known.model.2.1,bind,Option.bind_some,known.model.1]
      cases f.sink.pending? (index.eval f.env).toNat with
      | none =>
        exact ⟨_,rfl,known.write inj (destination_ok hy) 0,rfl,by simp [State.write,active]⟩
      | some w =>
        -- The replacement sees the saved word. Set the flag only afterwards,
        -- even when its name is also used in the replacement expression.
        have saved := known.write inj (destination_ok hx) w
        simp only [lowerExpr_sound he _ _ saved.model.2.1,Option.bind_some]
        let sink := f.sink.put (index.eval f.env).toNat (value.eval (f.write old w).env)
        have changed : Matched slot readers rs {s.write x w with sink} {f.write old w with sink} :=
          ⟨⟨rfl,saved.model.2⟩,saved.lengths⟩
        exact ⟨_,rfl,changed.write inj (destination_ok hy) 1,rfl,by simp [State.write,active]⟩
    all_goals contradiction
  | seq a b ha hb =>
    rw [lower] at ok
    obtain ⟨p,hp,tail⟩ := passed ok
    obtain ⟨q,hq,done⟩ := passed tail
    cases done
    intro s f known k active
    let step := (a.code rs).run Stream.sem f k
    obtain ⟨t,run,ht,ct,exit⟩ := ha hp _ _ known k active
    simp only [Code.eval,run,Option.bind_some,Stream.Block.code,Prog.run,Prog.thenRun,
      Stream.guardRunning_run,← ht.model.2.2]
    cases stop : t.stopped with
    | true =>
      have enabled := exit stop
      rw [enabled]
      exact ⟨t,rfl,ht,ct,fun _ => by simp [Stream.Block.exits,enabled]⟩
    | false =>
      obtain ⟨r,finish,hr,cr,hExit⟩ := hb hq t step.1 ht (step.2.cells.remaining k) stop
      simp only [Bool.and_false,Bool.false_eq_true,ite_false]
      exact ⟨r,finish,hr,cr.trans ct,fun h => by simp [Stream.Block.exits,hExit h]⟩
  | branch g y n hy hn =>
    cases g with
    | running => contradiction
    | probe reader e key =>
      rw [lower] at ok
      obtain ⟨i,hs,tail⟩ := passed ok
      obtain ⟨t,he,tail⟩ := passed tail
      obtain ⟨p,hp,tail⟩ := passed tail
      obtain ⟨q,hq,done⟩ := passed tail
      cases done
      intro s f known k active
      let rest := (Usage.tick (Stream.Test.probe reader e key).cost).cells.remaining k
      simp only [Stream.Block.code,Prog.run,Prog.thenRun,Stream.sem,Stream.Test.choose,
        Code.eval,lowerExpr_sound he f.env s.env known.model.2.1,bind,Option.bind_some]
      cases hit : (Stream.readAt rs reader)[(e.eval f.env).toNat]? with
      | none =>
        obtain ⟨r,run,hr,cr,exit⟩ := hn hq s f known rest active
        exact ⟨r,run,hr,cr,fun h => by simp [Stream.Block.exits,exit h]⟩
      | some v =>
        have ready := known.write inj (destination_ok hs) v
        obtain ⟨r,run,hr,cr,exit⟩ := hy hp _ _ ready rest active
        exact ⟨r,run,hr,cr,fun h => by simp [Stream.Block.exits,exit h]⟩
    | cond e =>
      rw [lower] at ok
      obtain ⟨t,he,tail⟩ := passed ok
      obtain ⟨p,hp,tail⟩ := passed tail
      obtain ⟨q,hq,done⟩ := passed tail
      cases done
      intro s f known k active
      simp only [Stream.Block.code,Prog.run,Prog.thenRun,Stream.sem,Stream.Test.choose,
        Code.eval,lowerExpr_sound he f.env s.env known.model.2.1,bind,Option.bind_some]
      by_cases zero : e.eval f.env = 0
      · simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,Sum.elim_inr]
        obtain ⟨r,run,hr,cr,exit⟩ := hn hq s f known
          ((Usage.tick (Stream.Test.cond e).cost).cells.remaining k) active
        exact ⟨r,run,hr,cr,fun h => by simp [Stream.Block.exits,exit h]⟩
      · simp only [bne_iff_ne.mpr zero,zero,ite_true,ite_false,Sum.elim_inl]
        obtain ⟨r,run,hr,cr,exit⟩ := hy hp s f known
          ((Usage.tick (Stream.Test.cond e).cost).cells.remaining k) active
        exact ⟨r,run,hr,cr,fun h => by simp [Stream.Block.exits,exit h]⟩
  | scan scan b ih =>
    rw [lower] at ok
    obtain ⟨wrap,ht,tail⟩ := passed ok
    obtain ⟨p,hp,done⟩ := passed tail
    cases done
    exact scan_sound (lowerScan_sound ht inj bound room rs fits) (ih hp)

/-- Executing a successfully lowered block preserves the complete sink
and all mapped locals for inputs in the declared regions and any source store allowance.
Only a syntactically reachable exit may leave the block stopped. -/
theorem lower_sound {b : Stream.Block} {code : Code}
    (ok : lower slot base readers capacity b = .ok code)
    (inj : ∀ x y i, slot x = some i → slot y = some i → x = y)
    (rs : Stream.Readers) (s : State) (f : Stream.Frame) (known : Models slot s f) (k : Nat)
    (running : s.stopped = false) (bound : ∀ x i, slot x = some i → i < base)
    (room : readers + 4 ≤ base)
    (lengths : ∀ i, i < readers → (s.env (lenSlot i)).toNat = (Stream.readAt rs i).length)
    (fits : ∀ i, (Stream.readAt rs i).length ≤ capacity i) :
    ∃ r, code.eval rs s = some r ∧ Models slot r ((b.code rs).run Stream.sem f k).1 ∧
      (r.stopped = true → b.exits = true) := by
  obtain ⟨r,run,hr,_,exit⟩ :=
    simulates ok inj bound room rs fits s f ⟨known,lengths⟩ k running
  exact ⟨r,run,hr.model,exit⟩

end Lorenz.Plugin
