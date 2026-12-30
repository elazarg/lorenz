import Lorenz.Wasm.Encode
import Lorenz.Wasm.WordCheck
import Lorenz.Wasm.Sweep
import Lorenz.Wasm.Reuse

/-!
# Candidate generation for open word functions

Try the original and simplified formulas, inlining versus storing common
subexpressions, eager versus conditional evaluation, and cheaper stack
orders for commutative operators. The checker reconstructs each candidate
from its bytes. It does not consume the generator's syntax tree.
-/
namespace Lorenz.Wasm.Kernel

deriving instance Hashable for Scalar.Un
deriving instance Hashable for Scalar.Bin
deriving instance Hashable for Scalar.Term

private inductive Sharing where
  | inlineAll | repeated | storeAll
  deriving DecidableEq

private structure Strategy where
  share : Sharing
  branch : Bool
  fast : Bool

private abbrev Counts := Std.HashMap Term Nat

private def count (t : Term) (m : Counts) : Counts :=
  let n := m.getD t 0
  let m := m.insert t (n+1)
  if n ≠ 0 then m else
  match t with
  | .lit _ | .var _ => m
  | .unary _ a => count a m
  | .bin _ a b => count b (count a m)
  | .select c a b => count b (count a (count c m))

-- Some source operations read a value once but their lowering reads it
-- again for a comparison or a safety guard. Keep the source count as
-- well, since saving a cheap operand can lose on other resource axes.
private def machineUses (uses : Counts) : Counts :=
  let twice := fun (m : Counts) (x : Term) => match x with
    | .lit _ | .var _ => m
    | _ => if m.getD x 0 < 2 then m.insert x 2 else m
  uses.fold (fun m t _ => match t with
    | .bin .min x y | .bin .max x y => twice (twice m x) y
    | .bin .mod x y => if direct .rem y then m else twice (twice m x) y
    | .bin .div _ y => if direct .div y then m else twice m y
    | .bin .shr _ y | .bin .shl _ y => if direct .shr y then m else twice m y
    | _ => m) uses

private structure Locals where
  next : Nat
  uses : Counts
  slots : Std.HashMap Term Nat := {}
  writes : List Expr := []

private abbrev Build := StateM Locals

private def assign (opt : Strategy) (t : Term) (make : Build Expr) : Build Expr := do
  let uses := (← get).uses
  let save := match opt.share with
    | .inlineAll => false
    | .repeated => decide (uses.getD t 0 > 1)
    | .storeAll => true
  if !save then return ← make
  if opt.fast then
    if let some i := (← get).slots[t]? then return .get i
  let value ← make
  let s ← get
  set {s with next := s.next + 1, slots := s.slots.insert t s.next, writes := value :: s.writes}
  return .get s.next

private def chooseArm (opt : Strategy) (c x y : Expr) :=
  if opt.branch then Expr.branch c x y else Expr.select x y c

private def operation (opt : Strategy) (op : Scalar.Bin) (x y : Expr) (right : Term) : Expr :=
  let raw := fun f => if opt.fast && direct f right then Expr.bin f x y else guardOp f x y
  match op with
  | .min => chooseArm opt (.bin .le x y) x y
  | .max => chooseArm opt (.bin .le x y) y x
  | .add => raw .add | .sub => raw .sub | .mul => raw .mul
  | .div => raw .div | .mod => raw .rem
  | .eq => raw .eq | .ne => raw .ne | .lt => raw .lt
  | .le => raw .le | .gt => raw .gt | .ge => raw .ge
  | .band => raw .band | .bor => raw .bor | .bxor => raw .xor
  | .shl => raw .shl | .shr => raw .shr

private def emit (opt : Strategy) : Term → Build Expr
  | .lit w => pure (.const w)
  | .var i => pure (.get i)
  | .unary op x => assign opt (.unary op x) do
    let a ← emit opt x
    return match op with
      | .neg => .bin .sub (.const 0) a
      | .bnot => .bin .xor a (.const (BitVec.allOnes 32))
      | .not => .eqz a
  | .bin op x y => assign opt (.bin op x y) do
    return operation opt op (← emit opt x) (← emit opt y) y
  | .select c x y => assign opt (.select c x y) do
    return chooseArm opt (← emit opt c) (← emit opt x) (← emit opt y)

-- Count before emitting: a nested min or a guard can duplicate an operand.
private def size (fuel : Nat) (e : Expr) : Option Nat := do
  let n+1 := fuel | none
  match e with
  | .const _ | .get _ => return n
  | .eqz x => size n x
  | .bin _ x y => size (← size n x) y
  | .branch c x y | .select x y c => size (← size (← size n c) x) y

private def exchange : Bin → Bool
  | .eq | .ne | .add | .mul | .band | .bor | .xor => true
  | _ => false

/-- Evaluate the more demanding operand first if the operation allows it. -/
private def schedule : Expr → Expr × Cost
  | .bin op a b =>
    let (x,s) := schedule a
    let (y,t) := schedule b
    if exchange op && s.stack < t.stack then (.bin op y x,t.binary s)
    else (.bin op x y,s.binary t)
  | .branch c a b =>
    let (v,k) := schedule c
    let (x,s) := schedule a
    let (y,t) := schedule b
    (.branch v x y,k.branch s t)
  | .select a b c =>
    let (x,s) := schedule a
    let (y,t) := schedule b
    let (v,k) := schedule c
    (.select x y v,s.select t k)
  | .eqz a =>
    let (x,s) := schedule a
    (.eqz x,s.unary)
  | e => (e,e.cost)

private def build (arity : Nat) (t : Term) (uses : Counts) (opt : Strategy) : Option Module := do
  let (out,locals) := emit opt t {next := arity,uses}
  guard (locals.writes.length ≤ maxAssignments)
  let mut left ← size 32768 out
  for e in locals.writes do left ← size left e
  let order := fun e => if opt.fast then (schedule e).1 else e
  let b := locals.writes.foldl (fun b e => Body.save (order e) b) (.ret (order out))
  return ⟨arity,b,.empty⟩

private def label (strategy : Strategy) :=
  if !strategy.fast then "baseline" else
    let layout := match strategy.share with
      | .inlineAll => "inline"
      | .repeated => "share"
      | .storeAll => "locals"
    layout ++ if strategy.branch then "-if" else "-select"

/-- The validator replays every assignment using the encoded local index.
Keep the original available for comparison and for the baseline. -/
private def variants (name : String) (m : Module) (baseline : Bool) : List Proposal := Id.run do
  let mut ps := []
  if m.arity + m.body.locals ≤ maxLocals then ps := [⟨name,m.encode⟩]
  if !baseline then
    if let some body := Reuse.allocate m.arity m.body then
      let compact := {m with body}
      ps := ps ++ [⟨"reuse-" ++ name,compact.encode⟩]
  return ps

-- A loop can stop at zero because all later updates would be inert.
-- Try continuing through such exits. No syntactic test can justify that
-- assumption. Ask the existing word solver about the whole result.
private def continuePastZero : Term → Term
  | .select c x y =>
    let keep : Unit → Term := fun _ : Unit => .select (continuePastZero c) (continuePastZero x) (continuePastZero y)
    match c with
    | .bin .eq _ (.lit z) | .bin .eq (.lit z) _ => if z = 0 then continuePastZero y else keep ()
    | .bin .ne _ (.lit z) | .bin .ne (.lit z) _ => if z = 0 then continuePastZero x else keep ()
    | _ => keep ()
  | .bin op x y => .bin op (continuePastZero x) (continuePastZero y)
  | .unary op x => .unary op (continuePastZero x)
  | x => x

private def continuations (t s : Term) : List (String × Term) := Id.run do
  unless Affine.fits 8192 [t] do return []
  let u := continuePastZero s
  if u == s || !same t u then return []
  return [("continue-",u),("continue-",u.canonical)]

/-- A proved public formula is another implementation candidate. Only the
ordinary byte validator may approve the code it produces. -/
def proposals (arity : Nat) (t : Term) (baseline : Bool) (promise : Option Term := none) :
    List Proposal := Id.run do
  let mut seen : Std.HashSet ByteArray := {}
  let mut choices := []
  let terms := if baseline then [("",t)] else
    let s := simplify t
    [("",t),("",s.canonical)] ++ promise.toList.map ("promise-",·) ++ continuations t s
  let mut tried : Std.HashSet Term := {}
  for (origin,term) in terms do
    if tried.contains term then continue
    tried := tried.insert term
    let uses := count term {}
    let modes : List (String × Sharing × Counts) := if baseline then [("",.storeAll,uses)] else
      let extra := machineUses uses
      [("",.inlineAll,uses),("",.repeated,uses),("",.storeAll,uses)] ++
        if extra == uses then [] else [("guard-",.repeated,extra)]
    for (kind,share,counts) in modes do
      for branch in (if baseline then [false] else [false,true]) do
        let plan : Strategy := ⟨share,branch,!baseline⟩
        if let some m := build arity term counts plan then
          for p in variants (origin ++ kind ++ label plan) m baseline do
            unless seen.contains p.bytes do
              seen := seen.insert p.bytes
              choices := p :: choices
  return choices.reverse

/-- Retain the source bindings in the fallback lowering. Each group
reads previously assigned slots and contributes at most one new slot.
All operations inside one group use the usual guarded instruction set. -/
private def emitBlock (arity : Nat) (b : Block) (baseline branch : Bool) : Option (List Proposal) := do
  guard (b.writes.length ≤ maxAssignments)
  let opt : Strategy := ⟨.inlineAll,branch,!baseline⟩
  let one := fun t => (emit opt t {next := arity, uses := {}}).1
  let out := one b.out
  let mut left ← size 32768 out
  let mut body := Body.ret out
  for x in b.writes.reverse do
    let e := one x
    left ← size left e
    body := .save e body
  let name := if baseline then "baseline" else if branch then "bindings-if" else "bindings-select"
  return variants name ⟨arity,body,.empty⟩ baseline

private def plans (arity : Nat) (b : Block) (baseline : Bool) (promise : Option Term) :
    List Proposal := Id.run do
  if b.writes.isEmpty then return proposals arity b.out baseline promise
  let saved := (emitBlock arity b baseline false).getD []
  if baseline then return saved
  let branches := ((emitBlock arity b false true).getD []).filter fun p =>
    !(saved.any (·.bytes == p.bytes))
  let some t := b.project arity | return saved ++ branches
  return saved ++ branches ++ proposals arity t.val false promise

/-- The output bound must be justified by the submitted code and prior
facts about the helper, never by the requested limit itself. -/
private def checkProgram {h : Scalar.Helper} (original : Program h) (goal : Option Nat)
    (bytes : ByteArray) : Except String (Certificate (spec h) bytes) := do
  let c ← validateProgram original bytes
  if let some k := goal then
    let hi := (feedback c).val
    if hi > k then throw s!"target proves result<={hi}, insufficient for result<={k}"
  return c

def check {h : Scalar.Helper} (original : Source h) (goal : Option Nat) (bytes : ByteArray) :
    Except String (Certificate (spec h) bytes) :=
  checkProgram ⟨⟨[],original.val⟩,original.property⟩ goal bytes

def compile (h : Scalar.Helper) (req : Request) (goal : Option Nat := none)
    (input : Option ByteArray := none) (submitted : List Proposal := []) (sweep : Option Sweep := none) :
    Except String (Solution (spec h) req) := do
  let original ← program h
  let candidates := match input with
    | some bytes => [⟨"binary",bytes⟩]
    | none => plans h.params.length original.val req.baseline h.result
  match sweep with
  | some s => s.solve req candidates (checkProgram original goal) submitted
  | none => solve req candidates (checkProgram original goal) submitted

structure Witness (h : Scalar.Helper) where
  bytes : ByteArray
  certificate : Certificate (spec h) bytes

/-- Use only public callee facts while discharging a source clause. On a
miss report the best bound found, without claiming it is optimal. -/
def proveBound (h : Scalar.Helper) (goal : Nat) : Option (Witness h) := do
  let original ← (program h .contract).toOption
  let mut prior := h.upper
  let mut best : Option (Witness h) := none
  for plan in plans h.params.length original.val false h.result do
    if let .ok c := validateProgram original plan.bytes then
      let b := feedback c
      if b.val ≤ goal then return ⟨plan.bytes,c⟩
      if b.val < prior then
        best := some ⟨plan.bytes,c⟩
        prior := b.val
  best

end Lorenz.Wasm.Kernel
