import Lorenz.Wasm.Ceiling.Code

/-!
# Prefix cost of a single Wasm invocation

A transition costs one tick. The last charged operation can trap or
be interrupted, even at an import. Host work and re-entry have their
own accounts. For the count we may also follow a fictitious continuation
of a trapping arithmetic operation, with zero as its result.

The decoder verifies that labels have empty operand stacks at entry and
that branches need no stack unwinding. The usual Wasm validator still
checks types and indices. In particular a 64-bit slot is never consumed
by an i32 operation without conversion.
-/
namespace Lorenz.Wasm.Ceiling

structure Frame where
  pc : Nat
  env : Env
  stack : List Word

inductive Action where
  | stop
  | resume (next : Frame)
  | branch (test : Word) (taken fall : Frame)
  | read (next : Word → Frame)
  | bad

def Action.advance (v : Word) : Action → Option Frame
  | .stop | .bad => none
  | .resume s => some s
  | .branch test yes no => some (if test = 0 then no else yes)
  | .read k => some (k v)

def act (pc : Nat) (e : Env) : Op → List Word → Action
  | .ret, _ => .stop
  | .const x, s => .resume ⟨pc+1,e,x::s⟩
  | .get i, s => .resume ⟨pc+1,e,e i::s⟩
  | .set i, x::s => .resume ⟨pc+1,store e i x,s⟩
  | .tee i, x::s => .resume ⟨pc+1,store e i x,x::s⟩
  | .eqz, x::s => .resume ⟨pc+1,e,truth (x == 0)::s⟩
  | .bin op, b::a::s => .resume ⟨pc+1,e,(op.apply a b).getD 0::s⟩
  | .select, t::b::a::s => .resume ⟨pc+1,e,(if t = 0 then b else a)::s⟩
  | .block, s | .loop, s => .resume ⟨pc+1,e,s⟩
  | .br dst, s => .resume ⟨dst,e,s⟩
  | .brIf dst, t::s => .branch t ⟨dst,e,s⟩ ⟨pc+1,e,s⟩
  | .opaqueOp n push, s =>
    if s.length < n then .bad
    else if push then .read fun v => ⟨pc+1,e,v::s.drop n⟩
    else .resume ⟨pc+1,e,s.drop n⟩
  | _, _ => .bad

/-- Every finite prefix is observable. The last operation need only be
attempted. Infinite guest computation would have prefixes of all lengths. -/
inductive Prefix (code : List Op) : Frame → Nat → Prop where
  | nil (s : Frame) : Prefix code s 0
  | last {s : Frame} {op : Op} (fetched : code[s.pc]? = some op) : Prefix code s 1
  | step {s t : Frame} {op : Op} (fetched : code[s.pc]? = some op)
      (v : Word) (moved : (act s.pc s.env op s.stack).advance v = some t)
      {n : Nat} (rest : Prefix code t n) : Prefix code s (n+1)

def initial (args : List Word) : Frame :=
  ⟨0, fun i => args[i]?.getD 0, []⟩

/-- Price the original public argument. The guest may overwrite it.
A longer input may take a cheaper path. -/
def CoversBy (p : Entry) (N : Nat) (price : Nat → Nat) : Prop :=
  ∀ (n : Word) (args : List Word), n.toNat ≤ N → args.length + 1 = p.arity →
    ∀ k, Prefix p.code (initial (n::args)) k → k ≤ price n.toNat

def Covers (p : Entry) (N allowance : Nat) : Prop :=
  CoversBy p N (fun _ => allowance)

end Lorenz.Wasm.Ceiling
