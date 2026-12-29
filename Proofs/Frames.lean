import Lorenz.Proof
import Lorenz.Stream.Append

/-!
# Exact framing and validation for the exported streams

One pass over an immutable reader computes both a list and a word.
A successful decode consumes the entire wire, including its unique
terminator. An unsuccessful decode can already have emitted a prefix.
These are statements about stream results, independent of whether a
caller admits the write pass or publishes the output.
-/
namespace Lorenz.Library.Frames
open Named Lorenz.Stream Scalar

def encoderSource := include_str "../lib/framing.lorlib"
def decoderSource := include_str "../examples/plugins/decode-frame.lorlib"
def fastSource := include_str "../examples/plugins/decode-frame-fast.lorlib"

def encoder : StreamExport encoderSource ⟨"stuffFrame", 1, 0, true⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

def decoder : StreamExport decoderSource ⟨"decodeFrame", 1, 0, true⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

def fast : StreamExport fastSource ⟨"decodeFrame", 1, 0, true⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

def encode (payload : List Word) := encoder.provider.run [payload] []

def decode (wire : List Word) := decoder.provider.run [wire] []

def decodeFast (wire : List Word) := fast.provider.run [wire] []

private def set (key : String) (value : Expr) : Block := .step (.assign key value)
private def emit (value : Expr) : Block := .step (.emit value)
private def eq (key : String) (n : Word) : Expr := .bin .eq (.var key) (.lit n)
private def arm (key : String) (n : Word) (yes no : Block) : Block :=
  .seq .skip (.branch (.cond (eq key n)) yes no)

private def encoderStep : Block :=
  .seq (.seq (.seq .skip (set "frame.raw" (.bin .add (.var "frame.raw") (.lit 1))))
    (.branch (.cond (eq "x" 0)) (.seq .skip (emit (.lit 0))) .skip))
    (emit (.var "x"))

private def encoderBody : Block :=
  .seq (.seq (.seq (.seq (.seq .skip (.seq .skip (set "frame.raw" (.lit 0))))
    (.scan (.each 0 "x") encoderStep)) (emit (.lit 0))) (emit (.lit 1)))
    (set "$result" (.var "frame.raw"))

private def phase (n : Word) := Block.seq .skip (set "phase" (.lit n))

private def decoderStep (escapeFirst : Bool) : Block :=
  let plain := arm "x" 0 (phase 1) (.seq .skip (emit (.var "x")))
  let escape := arm "x" 0 (.seq (.seq .skip (emit (.lit 0))) (set "phase" (.lit 0)))
    (arm "x" 1 (phase 2) (phase 3))
  if escapeFirst then arm "phase" 1 escape (arm "phase" 0 plain (phase 3))
  else arm "phase" 0 plain (arm "phase" 1 escape (phase 3))

private def decoderBody (escapeFirst : Bool) : Block :=
  .seq (.seq (phase 0) (.scan (.each 0 "x") (decoderStep escapeFirst)))
    (set "$result" (eq "phase" 2))

private theorem encoder_body : encoder.provider.body = encoderBody := by kernel_rfl
private theorem decoder_body : decoder.provider.body = decoderBody false := by kernel_rfl
private theorem fast_body : fast.provider.body = decoderBody true := by kernel_rfl

/- A frame records output in reverse. Project one register and the
output stack, and keep the cursor stack separate from that projection. -/
private abbrev Registers := Word × List Word
private def observe (key : String) (f : Frame) : Registers := (f.env key, f.output)

private def Implements (key : String) (body : Block) (step : Registers → Word → Registers) :=
  ∀ rs (f : Frame) x k,
    let result := ((body.code rs).run sem (f.write "x" x) k).1
    observe key result = step (observe key f) x ∧ result.cursors = f.cursors

private theorem scanned {key : String} {body : Block} {step : Registers → Word → Registers}
    (h : Implements key body step) (noBreak : body.exits = false)
    (xs : List Word) (f : Frame) (k : Nat) :
    observe key (((Block.scan (.each 0 "x") body).code [xs]).run sem f k).1 =
      xs.foldl step (observe key f) := by
  let visit : Code := .seq (.prim (.step (.advance (.each 0 "x")))) (body.code [xs])
  have go (ws : List Word) (s : Frame) (u : Nat) (cursor : s.cursors = (ws,[]) :: f.cursors) :
      observe key (Prog.iter (visit.run sem) ws.length s u).1 = ws.foldl step (observe key s) := by
    induction ws generalizing s u with
    | nil => rfl
    | cons x ws ih =>
      let next := {s with cursors := (ws,[]) :: f.cursors}
      have advance : (Scan.each 0 "x").advance s = next.write "x" x := by
        simp [Scan.advance, cursor, next]
      have one := h [xs] next x ((Usage.tick 1).cells.remaining u)
      have visit_eq : observe key (visit.run sem s u).1 = step (observe key s) x ∧
          (visit.run sem s u).1.cursors = (ws,[]) :: f.cursors := by
        simp only [visit, Prog.run, Prog.thenRun, sem, Act.apply, advance]
        exact one
      simp only [List.length_cons, Prog.iter, Prog.thenRun, List.foldl_cons]
      rw [ih _ _ visit_eq.2, visit_eq.1]
  rw [Block.code, noBreak]
  exact go xs {f with cursors := (xs,[]) :: f.cursors} ((Usage.tick 1).cells.remaining k) rfl

private theorem read_write (f : Frame) (key name : String) (x : Word) :
    (f.write key x).env name = if name = key then x else f.env name := by
  by_cases same : name = key
  · simp [same, Frame.env, Frame.write]
  have neq : (name == key) = false := beq_eq_false_iff_ne.mpr same
  have keep (vars : List (String × Word)) :
      (vars.filter (·.1 != key)).lookup name = vars.lookup name := by
    induction vars with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨a,b⟩ := p
      by_cases identical : a = key
      · simp [identical, neq, ih, List.lookup]
      · simp [identical, ih, List.lookup]
  simp [Frame.write, Frame.env, List.lookup, same, neq, keep]

private theorem test_eq (rs : Readers) (f : Frame) (key : String) (x : Word) :
    (Test.cond (eq key x)).choose rs f =
      if f.env key = x then .inl f else .inr f := by
  by_cases h : f.env key = x <;> simp [Test.choose, eq, Expr.eval, Expr.run, Bin.eval, flag, h]

private theorem read_stack (f : Frame) o c stopped :
    Frame.env ⟨f.vars, o, c, stopped⟩ = f.env := rfl

private theorem pushed (f : Frame) (x : Word) vars cursors stopped :
    Frame.output ⟨vars, f.sink.push x, cursors, stopped⟩ = x :: f.output := rfl

private def stuff (s : Registers) (x : Word) : Registers :=
  (s.1 + 1, if x = 0 then 0 :: 0 :: s.2 else x :: s.2)

private def consume (s : Registers) (x : Word) : Registers :=
  if s.1 = 0 then
    if x = 0 then (1, s.2) else (0, x :: s.2)
  else if s.1 = 1 then
    if x = 0 then (0, 0 :: s.2) else if x = 1 then (2, s.2) else (3, s.2)
  else (3, s.2)

private theorem stuff_step : Implements "frame.raw" encoderStep stuff := by
  intro rs f x k
  by_cases zero : x = 0#32 <;>
    simp [encoderStep, set, emit, Block.code, Block.exits, guardRunning, Prog.run,
      Prog.thenRun, sem, test_eq,
      Act.apply, Expr.eval, Expr.run, Bin.eval, observe, read_write, read_stack, pushed, stuff, zero] <;>
    exact ⟨rfl, rfl⟩

private theorem write_output (f : Frame) k x : (f.write k x).output = f.output := rfl
private theorem write_cursor (f : Frame) k x : (f.write k x).cursors = f.cursors := rfl

private theorem consume_step (order : Bool) : Implements "phase" (decoderStep order) consume := by
  intro rs f x k
  cases order <;>
    simp [decoderStep, arm, phase, set, emit, Block.code, Block.exits, guardRunning, Prog.run,
      Prog.thenRun, sem, test_eq,
      Act.apply, Expr.eval, Expr.run, observe, read_write, consume]
  all_goals
    repeat' (split <;> simp [*, read_write, read_stack, pushed, write_output, write_cursor])

private def encoded (s : Registers) : List Word × Word :=
  ((1 :: 0 :: s.2).reverse, s.1)

private def decoded (s : Registers) : List Word × Word :=
  (s.2.reverse, flag (s.1 == 2))

private theorem encoder_run (f : Func) (body : f.body = encoderBody) (xs : List Word) :
    f.run [xs] [] = encoded (xs.foldl stuff (0,[])) := by
  unfold Func.run Func.pass
  rw [body]
  let start := (f.start [xs] []).write "frame.raw" 0
  exact congrArg encoded (scanned stuff_step rfl xs start 0)

private theorem decoder_run (f : Func) (order : Bool) (body : f.body = decoderBody order)
    (xs : List Word) : f.run [xs] [] = decoded (xs.foldl consume (0,[])) := by
  unfold Func.run Func.pass
  rw [body]
  let start := (f.start [xs] []).write "phase" 0
  exact congrArg decoded (scanned (consume_step order) (by cases order <;> rfl) xs start 0)

/-- A payload zero takes two wire words. Every other word takes one. -/
def escape (x : Word) : List Word := if x = 0 then [0,0] else [x]

/-- Append exactly one terminator after the escaped payload. -/
def frame (payload : List Word) : List Word := payload.flatMap escape ++ [0,1]

private theorem stuffing (xs : List Word) (s : Registers) :
    xs.foldl stuff s = (s.1 + BitVec.ofNat 32 xs.length, (xs.flatMap escape).reverse ++ s.2) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.length_cons, Nat.add_comm xs.length 1, BitVec.ofNat_add]
    by_cases h : x = 0#32 <;> simp [stuff, escape, h, BitVec.add_assoc]

private theorem unstuffing (xs rev : List Word) :
    (xs.flatMap escape).foldl consume (0,rev) = (0,xs.reverse ++ rev) := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.foldl_append, List.reverse_cons, List.append_assoc]
    by_cases h : x = 0#32 <;> simp [escape, h, consume] <;> exact ih _

private def ValidPrefix (wire : List Word) (s : Registers) : Prop :=
  s.1 ≠ 3 → wire = s.2.reverse.flatMap escape ++
    (if s.1 = 0 then [] else if s.1 = 1 then [0] else [0,1])

private theorem next_valid {wire : List Word} {s : Registers}
    (h : ValidPrefix wire s) (x : Word) : ValidPrefix (wire ++ [x]) (consume s x) := by
  by_cases p : s.1 = 0#32
  · rw [h (by simp [p])]
    by_cases hx : x = 0#32 <;> simp [ValidPrefix, consume, escape, p, hx]
  by_cases q : s.1 = 1#32
  · rw [h (by simp [q])]
    by_cases hx : x = 0#32 <;> by_cases hy : x = 1#32 <;>
      simp [ValidPrefix, consume, escape, q, hx, hy]
  simp [ValidPrefix, consume, p, q]

private theorem valid (wire : List Word) : ValidPrefix wire (wire.foldl consume (0,[])) := by
  have go (rest seen : List Word) (s : Registers) (h : ValidPrefix seen s) :
      ValidPrefix (seen ++ rest) (rest.foldl consume s) := by
    induction rest generalizing seen s with
    | nil => simpa using h
    | cons x xs ih =>
      rw [List.append_cons, List.foldl_cons]
      exact ih _ _ (next_valid h x)
  exact go wire [] (0,[]) (fun _ => rfl)

private theorem read_frame (payload : List Word) :
    (frame payload).foldl consume (0,[]) = (2,payload.reverse) := by
  rw [frame, List.foldl_append, unstuffing, List.append_nil]
  rfl

private theorem rejected (suffix rev : List Word) :
    suffix.foldl consume (3,rev) = (3,rev) := by
  induction suffix with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem complete (wire : List Word)
    (accepted : (decoded (wire.foldl consume (0,[]))).2 = 1) :
    wire = frame (decoded (wire.foldl consume (0,[]))).1 := by
  have closed : (wire.foldl consume (0#32,[])).1 = 2#32 := by
    simpa [decoded, flag] using accepted
  simpa [decoded, frame, closed] using valid wire (by simp [closed])

private theorem written (payload : List Word) :
    encode payload = encoded (payload.foldl stuff (0,[])) :=
  encoder_run encoder.provider encoder_body payload

private theorem read (wire : List Word) :
    decode wire = decoded (wire.foldl consume (0,[])) :=
  decoder_run decoder.provider false decoder_body wire

/-- The return word counts the original payload modulo 2^32. -/
theorem encode_eq (payload : List Word) :
    encode payload = (frame payload, BitVec.ofNat 32 payload.length) := by
  rw [written, stuffing]
  simp [encoded, frame]

/-- The alternative provider agrees even on the words emitted before failure. -/
theorem fast_eq (wire : List Word) : decodeFast wire = decode wire := by
  rw [read]
  exact decoder_run fast.provider true fast_body wire

theorem decode_frame (payload : List Word) : decode (frame payload) = (payload, 1) := by
  rw [read, read_frame]
  simp [decoded, flag]

/-- The actual provider recovers every payload, including embedded zeroes. -/
theorem roundtrip (payload : List Word) : decode (encode payload).1 = (payload, 1) := by
  rw [encode_eq]
  exact decode_frame payload

theorem roundtrip_fast (payload : List Word) : decodeFast (encode payload).1 = (payload, 1) := by
  rw [fast_eq, roundtrip]

/-- Exact success characterizes a single whole frame and its unique payload. -/
theorem decode_iff (wire payload : List Word) :
    decode wire = (payload, 1) ↔ wire = frame payload := by
  constructor
  · intro h
    have closed := complete wire
    rw [← read, h] at closed
    exact closed rfl
  · rintro rfl
    exact decode_frame payload

theorem accepts_iff (wire : List Word) :
    (decode wire).2 = 1 ↔ ∃ payload, wire = (encode payload).1 := by
  constructor
  · intro ok
    refine ⟨(decode wire).1, ?_⟩
    rw [encode_eq]
    exact (decode_iff _ _).mp (by rw [← ok])
  · rintro ⟨payload,exactWire⟩
    rw [exactWire, roundtrip]

theorem rejects_iff (wire : List Word) :
    (decode wire).2 = 0 ↔ ∀ payload, wire ≠ (encode payload).1 := by
  rw [← not_exists, ← accepts_iff, read]
  simp [decoded, flag]

/-- Trailing data invalidates the frame. The emitted prefix may look
like a perfectly good payload, so the validity word matters. -/
theorem trailing (payload : List Word) (extra : Word) (rest : List Word) :
    decode (frame payload ++ extra :: rest) = (payload, 0) := by
  rw [read, List.foldl_append, read_frame, List.foldl_cons]
  change decoded (rest.foldl consume (3, payload.reverse)) = _
  rw [rejected]
  simp [decoded, flag]

/-- These three providers only append. Each pass therefore needs exactly
as many output slots as it emits, including on a rejected wire. -/
theorem encoder_peak (payload : List Word) :
    (encoder.provider.pass [payload] []).1.sink.high = (frame payload).length := by
  have h := encoder.provider.peak_eq [payload] [] (by rw [encoder_body]; rfl)
  change _ = (encode payload).1.length at h
  rw [encode_eq] at h
  exact h

theorem decoder_peak (wire : List Word) :
    (decoder.provider.pass [wire] []).1.sink.high = (decode wire).1.length :=
  decoder.provider.peak_eq [wire] [] (by rw [decoder_body]; rfl)

theorem fast_peak (wire : List Word) :
    (fast.provider.pass [wire] []).1.sink.high = (decodeFast wire).1.length :=
  fast.provider.peak_eq [wire] [] (by rw [fast_body]; rfl)

theorem same_peak (wire : List Word) :
    (fast.provider.pass [wire] []).1.sink.high = (decoder.provider.pass [wire] []).1.sink.high := by
  rw [fast_peak, decoder_peak, fast_eq]

theorem roundtrip_peaks (payload : List Word) :
    (decoder.provider.pass [(encode payload).1] []).1.sink.high = payload.length ∧
    (fast.provider.pass [(encode payload).1] []).1.sink.high = payload.length := by
  rw [decoder_peak, fast_peak, roundtrip, roundtrip_fast]
  exact ⟨rfl,rfl⟩

end Lorenz.Library.Frames
