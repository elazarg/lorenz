import Lorenz.Variant
import Lorenz.Post

open Lorenz Lorenz.Named Lorenz.Static Lorenz.Scalar.Parse

-- Generate source from known addresses, wrapping the terminals in each
-- of the four possible product and sum selectors.
private structure Probe where
  ty : String
  key : String
  path : Fact.Path
  tag : Bool := false

private def probes : Nat → List Probe
  | 0 => [
    ⟨"array", "spare", [.fst], false⟩, ⟨"array", "length", [.snd], false⟩,
    ⟨"pending", "width", [.fst], false⟩, ⟨"pending", "spare", [.snd, .fst], false⟩,
    ⟨"pending", "length", [.snd, .snd], false⟩, ⟨"quota(Calls)", "balance", [], false⟩,
    ⟨"Parcel", "slots", [.snd, .fst, .fst], false⟩,
    ⟨"Parcel", "room", [.snd, .snd, .fst], false⟩,
    ⟨"Parcel", "filled", [.snd, .fst, .snd, .snd], false⟩,
    ⟨"Parcel", "length", [.snd, .snd, .snd], false⟩,
    ⟨"(array | pending)", "left", [.inl], true⟩, ⟨"(array | pending)", "right", [.inr], true⟩]
  | n+1 => (probes n).flatMap fun p => [
    ⟨s!"({p.ty}, unit)", "first." ++ p.key, .fst :: p.path, p.tag⟩,
    ⟨s!"(unit, {p.ty})", "second." ++ p.key, .snd :: p.path, p.tag⟩,
    ⟨s!"({p.ty} | unit)", "left." ++ p.key, .inl :: p.path, p.tag⟩,
    ⟨s!"(unit | {p.ty})", "right." ++ p.key, .inr :: p.path, p.tag⟩]

private def parse (p : Parser α) (src : String) : Except String α := do
  let (a, []) ← Parser.run p (← Scalar.lex src) | throw s!"trailing tokens in {src}"
  return a

-- Tie each primitive selector to the actual ownership observation.
-- The parser runs on a fixed declaration. The field equality holds
-- for every inhabitant, including reservations with unused capacity.
private def reads (k : Kind) (key : String) (amount : k.denote → Nat) : Prop :=
  let decl := parse (measureFields {} k) ("measure m = " ++ key)
  ∃ p, decl.toOption = some [("m", p, .measure)] ∧ ∀ x, (k.measure.view x).get p = amount x

example : reads (.quota "Calls") "balance" (fun q => q.balance) :=
  ⟨[], by decide +kernel, fun _ => rfl⟩
example : reads .buffer "spare" Buffer.spare := ⟨[.fst], by decide +kernel, fun _ => rfl⟩
example : reads .buffer "length" (fun b => b.data.length) :=
  ⟨[.snd], by decide +kernel, fun _ => rfl⟩
example : reads .pending "width" Pending.width := ⟨[.fst], by decide +kernel, fun _ => rfl⟩
example : reads .pending "spare" (fun p => p.buf.spare) :=
  ⟨[.snd, .fst], by decide +kernel, fun _ => rfl⟩
example : reads .pending "length" (fun p => p.buf.data.length) :=
  ⟨[.snd, .snd], by decide +kernel, fun _ => rfl⟩

-- Interpret a source-level refusal contract on arbitrary buffers. The
-- conclusion compares actual words even if the capacities differ.
private def refusal : List Fact.Clause :=
  let ps := [("a", Kind.buffer)]
  let rs := [("a", Kind.sum .pending .buffer)]
  (parse (postconditions {} ps rs) "ensures a.right.contents == a.contents").toOption.getD []

example (a b : Buffer)
    (sat : Fact.Satisfies refusal
      ((Kind.pair .buffer .unit).measure.view (a, ()))
      ((Kind.pair (.sum .pending .buffer) .unit).measure.view (Sum.inr b, ()))) :
    b.data = a.data := by
  exact sat.contents_eq (p := [.fst, .inr, .snd]) (q := [.fst, .snd])
    (result := "a.right.contents") (arg := "a.contents") (by decide +kernel) rfl rfl

private def appended : List Fact.Clause :=
  let ps : Fields := [("a", .buffer), ("message", .word)]
  let rs : Fields := [("a", .sum .buffer .buffer)]
  (parse (postconditions {} ps rs)
    "ensures a.left.contents == a.contents ++ [message,0xFFFFFFFF]").toOption.getD []

example (a b : Buffer) (message : BitVec 32)
    (sat : Fact.Satisfies appended
      ((layout [("a", .buffer), ("message", .word)]).measure.view (a,message,()))
      ((layout [("a", .sum .buffer .buffer)]).measure.view (Sum.inl b, ()))) :
    b.data = a.data ++ [message,4294967295] := by
  have eq := sat.append_eq (p := [.fst, .inl, .snd]) (q := [.fst, .snd])
    (ts := [.ref [.snd,.fst], .lit 4294967295])
    (result := "a.left.contents") (arg := "a.contents ++ [message,4294967295]")
    (xs := a.data) (ys := b.data) (by decide +kernel) rfl rfl
  change b.data = a.data ++ [BitVec.ofNat 32 message.toNat,4294967295] at eq
  simpa using eq

-- The static cutoff must precede replication even for a hand-built
-- symbolic width beyond the named source limit.
example : Transfer.copies (some ⟨.input [.fst],[]⟩)
    (.known (.lit 4294967295)) (.known (.lit 1)) = none := by decide +kernel

private def neither : Fact.Clause :=
  ⟨[.fst,.inr,.inr],.exclude,"job.right.right","",[]⟩

-- An opaque path can neither establish nor contradict an exclusion.
example : Fact.Post.proves .unknown neither = false := by decide +kernel
example : Fact.Post.compatible .unknown neither = true := by decide +kernel
example : Fact.Post.proves (.pair (.inl .unknown) .unknown) neither = true := by decide +kernel
example : Fact.Post.compatible (.pair (.inr (.inr .unknown)) .unknown) neither = false := by
  decide +kernel

example (ticket : Pending) :
    Fact.locate (Kind.pending.measure.view ticket) [.snd, .snd] =
      some (.words ticket.buf.data) := rfl

private def check (ts : Types) (k : Kind) (src : String) (expected : Option Fact.Clause)
    (printed : Option String := none) : IO Unit := do
  let args : Fields := [("n", .word), ("a", .buffer), ("x", k)]
  let outs : Fields := [("b", .buffer), ("x", k), ("y", .sum .pending .buffer)]
  let got := parse (postconditions ts args outs) ("ensures " ++ src)
  match got, expected with
  | .ok [c], some want => if c == want && c.describe == printed.getD src then return
  | .error _, none => return
  | _, _ => pure ()
  throw (IO.userError s!"{src} on {repr k}: expected {repr expected}, got {repr got}")

def main : IO Unit := do
  let lib ← IO.ofExcept (parse (types []) "
    linear Ticket = (pending, array)
      measure booked = first.width measure empty = second.spare
      measure prefix = first.length measure count = second.length;
    linear Parcel = (saved, Ticket)
      measure slots = second.booked measure room = second.empty
      measure filled = second.prefix measure length = second.count;")
  let ts := lib.select ["Parcel"]
  let cases := (List.range 4).flatMap probes
  let comparisons := [(" >= ", Fact.Bound.lower, Fact.Direction.lower),
    (" <= ", Fact.Bound.upper, Fact.Direction.upper)]
  for p in cases do
    let k ← IO.ofExcept (parse (kind ts) p.ty)
    let key := "x." ++ p.key
    let result := Fact.Dir.snd :: .fst :: p.path
    let input := Fact.Dir.snd :: .snd :: .fst :: p.path
    let test := fun src want => check ts k src want none
    -- Input references and guards can never project through a sum.
    let allowed := !p.path.contains .inl && !p.path.contains .inr
    test key (if p.tag then some ⟨result, .tag, key, "", []⟩ else none)
    test ("!" ++ key) (if p.tag then some ⟨result, .exclude, key, "", []⟩ else none)
    if p.tag then test (key ++ " == 1") none
    else
      let cs ← IO.ofExcept (parse (postconditions ts [("n",.word)] [("b",.buffer),("x",k)])
        ("ensures " ++ key ++ " == n - 3"))
      let term := Fact.Term.ref [.fst] 3 0
      unless cs == [⟨result, .lower term, key, "n", []⟩, ⟨result, .upper term, key, "n", []⟩] do
        throw (IO.userError s!"equality lost a bound at {key}")
    for (op,bound,dir) in comparisons do
      test ("y.left when " ++ key ++ op ++ "3") (if allowed then
        some ⟨[.snd, .snd, .fst, .inl], .tag, "y.left", "", [⟨input, .lit 3, key, dir, ""⟩]⟩ else none)
      if p.tag then
        test (key ++ " when a.spare" ++ op ++ "7")
          (some ⟨result, .tag, key, "", [⟨[.snd, .fst, .fst], .lit 7, "a.spare", dir, ""⟩]⟩)
        test (key ++ " when a.spare" ++ op ++ "n")
          (some ⟨result, .tag, key, "", [⟨[.snd, .fst, .fst], .ref [.fst], "a.spare", dir, "n"⟩]⟩)
        test (key ++ op ++ "1") none
      else
        test (key ++ op ++ "0") (some ⟨result, bound (.lit 0), key, "", []⟩)
        for (suffix,term) in [("", Fact.Term.ref [.fst]), (" + 2", .ref [.fst] 0 2),
            (" - 3", .ref [.fst] 3 0), (" - 2 + 1", .ref [.fst] 2 1)] do
          let text := key ++ op ++ "n" ++ suffix
          test text (some ⟨result, bound term, key, "n", []⟩)
      test ("b.spare" ++ op ++ key) (if allowed then
        some ⟨[.fst, .fst], bound (.ref input), "b.spare", key, []⟩ else none)
      let len := "b.length" ++ op ++ key
      for (raw,printed,term) in [("+0x2", " + 2", Fact.Term.ref input 0 2),
          ("-3", " - 3", .ref input 3 0), ("-3+0x2", " - 3 + 2", .ref input 3 2),
          ("-0+4", " + 4", .ref input 0 4), ("-3+0", " - 3", .ref input 3 0),
          ("+0", "", .ref input), ("-0", "", .ref input)] do
        check ts k (len ++ raw) (if allowed then
          some ⟨[.fst, .snd], bound term, "b.length", key, []⟩ else none) (some (len ++ printed))

  let parcel ← IO.ofExcept (parse (kind ts) "Parcel")
  for (op,bound,dir) in comparisons do
    let top := "x.slots" ++ op ++ "n + 4294967295"
    check ts parcel top (some ⟨[.snd, .fst, .snd, .fst, .fst],
      bound (.ref [.fst] 0 4294967295), "x.slots", "n", []⟩)
    for key in ["x.second.booked", "x.slots.width", "x.booked", "y.left.spare.width",
        "y.right.width", "y.left.second.spare"] do
      check ts parcel (key ++ op ++ "1") none
    for rhs in ["1 when x.room >= 2", "4294967296", "n + 4294967296", "n - -1", "2 + 3",
        "x.room + n", "n - 2 + n", "n - 2 + 4294967296", "n + 1 - 2", "n - 2 - 3",
        "n - 2 + 1 + 3", "n - 2 + 1 - 3", "n - 1 +", "x.room * 2"] do
      check ts parcel ("x.slots" ++ op ++ rhs) none
    check ts (.sealed "Hidden" .buffer) ("x.length" ++ op ++ "0") none
    check ts (.sealed "Hidden" .pending) ("b.length" ++ op ++ "x.length") none
    check ts parcel ("y.left when n" ++ op ++ "1")
      (some ⟨[.snd, .snd, .fst, .inl], .tag, "y.left", "", [⟨[.fst], .lit 1, "n", dir, ""⟩]⟩)
    for bad in ["n.spare" ++ op ++ "1", "x.length - 1" ++ op ++ "1", "x.length" ++ op ++ "2 + 1",
        "x.length" ++ op ++ "4294967296", "x.length" ++ op ++ "n * 2"] do
      check ts parcel ("y.left when " ++ bad) none
  for bad in ["y.left when x.length == 2", "y.left when x.length < 2",
      "x.slots == 1 when x.room >= 1", "x.slots >= == n", "x.slots < 2", "x.slots <= n >= 1"] do
    check ts parcel bad none
  let eqs := fun n => String.join (List.replicate n "ensures b.length == 0 ")
  let parseEqs := fun n => parse (postconditions ts [] [("b",.buffer)]) (eqs n)
  unless (← IO.ofExcept (parseEqs 32)).length == 64 && (parseEqs 33).isOk == false do
    throw (IO.userError "equality must use both clause slots")
  IO.println s!"Checked {cases.length} resource paths on results, inputs and guards."
