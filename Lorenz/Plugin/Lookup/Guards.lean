import Lorenz.Plugin.Lookup.Spec
import Lorenz.Wasm.Segments

/-!
# Checks after a producer returns and before a lookup reads a key

These are two separate instruction sequences. The first starts with the
producer's flag and length on the stack. The second starts inside the
loop, for an existing record. Its successful path consumes one unit of
credit and reaches the load with the two field addresses on the stack.
Costs are local to each sequence and exclude its incoming operands and
surrounding labels.
-/
namespace Lorenz.Plugin.Lookup.Guards
open Wasm Wasm.Prefix

def stop (status : Word) : List Op := [.cond false [.const status,.ret] []]

private theorem stop_run (w : Env) (status test : Word) :
    run (stop status) w [test] =
      if test = 0 then some (.next w [],⟨1,0,1⟩)
      else some (.returned status,⟨3,1,1⟩) := by
  rw [stop,single,step]
  by_cases h : test = 0 <;> simp only [h,ite_true,ite_false] <;> rfl

private def test (s : Spec) (middle : Nat) : Expr :=
  let n := Expr.get middle
  let k := Expr.const (BitVec.ofNat 32 s.stride)
  let q := Expr.bin .div n k
  .bin .bor (.bin .rem n k) (.bin .gt q (.const (BitVec.ofNat 32 s.limit)))

private def fault (s : Spec) (n : Word) : Word :=
  let k := BitVec.ofNat 32 s.stride
  n % k ||| truth (n / k > BitVec.ofNat 32 s.limit)

private theorem valid (s : Spec) (n : Word) : fault s n = 0 ↔ s.valid n.toNat := by
  have stride : s.stride < 2^32 := Nat.lt_of_le_of_lt s.fits (by decide)
  have bound : s.limit < 2^32 := Nat.lt_of_le_of_lt s.bounded (by decide)
  dsimp only [fault]
  rw [show (0 : Word) = 0#32 from rfl,BitVec.or_eq_zero_iff]
  simp [truth,Spec.valid,BitVec.toNat_eq,BitVec.toNat_umod,BitVec.toNat_udiv,
    BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt stride,Nat.mod_eq_of_lt bound]

private theorem tested (s : Spec) (i : Nat) (w : Env) :
    run (expr (test s i)) w [] = some (.next w [fault s (w i)],⟨9,3,0⟩) := by
  have stride : s.stride < 2^32 := Nat.lt_of_le_of_lt s.fits (by decide)
  have pos := s.positive
  have nz : BitVec.ofNat 32 s.stride ≠ 0#32 := by
    simp [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt stride,Nat.ne_of_gt pos]
  have h : (test s i).eval w = some (fault s (w i)) := by
    simp [test,Expr.eval,Bin.apply,nz,fault]
  exact expr_run h []

def shape (s : Spec) (i : Nat) := expr (test s i) ++ stop 1

theorem shape_run (s : Spec) (i : Nat) (w : Env) :
    run (shape s i) w [] =
      if s.valid (w i).toNat then some (.next w [],⟨10,3,1⟩)
      else some (.returned 1,⟨12,3,1⟩) := by
  have check := stop_run w 1 (fault s (w i))
  simp only [valid] at check
  unfold shape
  by_cases good : s.valid (w i).toNat
  · simp only [ite_eq_left good] at check ⊢
    exact seq (tested s i w) check
  · simp only [ite_eq_right good] at check ⊢
    exact seq (tested s i w) check

def handoff (s : Spec) (i : Nat) : List Op :=
  [.set i,.eqz] ++ stop 1 ++ shape s i ++ [.const 0,.set 0]

theorem handoff_run (s : Spec) (i : Nat) (w : Env) (flag n : Word) :
    run (handoff s i) w [n,flag] =
      if flag = 0 then some (.returned 1,⟨5,1,1⟩)
      else if s.valid n.toNat then some (.next (store (store w i n) 0 0) [],⟨15,3,1⟩)
      else some (.returned 1,⟨15,3,1⟩) := by
  let v := store w i n
  have put : run [.set i,.eqz] w [n,flag] = some (.next v [truth (flag == 0)],⟨2,1,0⟩) := rfl
  have check := stop_run v 1 (truth (flag == 0))
  unfold handoff
  by_cases bad : flag = 0
  · simp [bad,truth] at put check ⊢
    exact stops (stops (seq put check) _) _
  simp only [beq_eq_false_iff_ne.mpr bad,ite_eq_right bad] at put check ⊢
  rw [ite_eq_left (show truth false = 0 from rfl)] at check
  have sh := shape_run s i v
  rw [show v i = n by simp [v,store]] at sh
  by_cases good : s.valid n.toNat
  · simp only [ite_eq_left good] at sh ⊢
    have init : run [.const 0,.set 0] v [] = some (.next (store v 0 0) [],⟨2,1,0⟩) := rfl
    exact seq (seq (seq put check) sh) init
  · simp only [ite_eq_right good] at sh ⊢
    exact stops (seq (seq put check) sh) _

def fieldExpr (k : Nat) : Expr :=
  .bin .shl (.bin .add (.get 0) (.const (BitVec.ofNat 32 k))) (.const 2)

def field (k : Nat) := expr (fieldExpr k)

def address (cursor : Word) (k : Nat) : Word := (cursor + BitVec.ofNat 32 k) <<< (2 : Nat)

private theorem field_run (w : Env) (k : Nat) (stack : Stack) :
    run (field k) w stack =
      some (.next w (address (w 0) k :: stack), ⟨5,stack.length+2,0⟩) :=
  expr_run (e := fieldExpr k) (show (fieldExpr k).eval w = some (address (w 0) k) from rfl) stack

def visit (s : Spec) : List Op :=
  [.get 4,.eqz] ++ stop 2 ++
    ([.get 4,.const 1,.bin .sub,.set 4] ++ field s.slot ++ field s.key)

theorem visit_run (s : Spec) (w : Env) :
    run (visit s) w [] =
      if w 4 = 0 then some (.returned 2,⟨5,1,1⟩)
      else some (.next (store w 4 (w 4 - 1)) [address (w 0) s.key,address (w 0) s.slot],
        ⟨17,3,1⟩) := by
  have get : run [.get 4,.eqz] w [] = some (.next w [truth (w 4 == 0)],⟨2,1,0⟩) := rfl
  have check := stop_run w 2 (truth (w 4 == 0))
  unfold visit
  by_cases bad : w 4 = 0
  · simp [bad,truth] at get check ⊢
    exact stops (seq get check) _
  simp only [beq_eq_false_iff_ne.mpr bad,ite_eq_right bad] at get check ⊢
  rw [ite_eq_left (show truth false = 0 from rfl)] at check
  let v := store w 4 (w 4 - 1)
  have pay : run [.get 4,.const 1,.bin .sub,.set 4] w [] = some (.next v [],⟨4,2,0⟩) := rfl
  exact seq (seq get check) (seq (seq pay (field_run v s.slot []))
    (field_run v s.key [address (w 0) s.slot]))

def response : List Op := [.eqz] ++ stop 5

/-- The value sits below the presence flag, and the destination address
survives the call. A missing reply returns before the store. -/
theorem response_run (w : Env) (present value dest : Word) :
    run response w [present,value,dest] =
      if present = 0 then some (.returned 5,⟨4,3,1⟩)
      else some (.next w [value,dest],⟨2,3,1⟩) := by
  have test : run [.eqz] w [present,value,dest] =
      some (.next w [truth (present == 0),value,dest],⟨1,3,0⟩) := rfl
  unfold response
  by_cases missing : present = 0
  · rw [ite_eq_left missing]
    have h : run (stop 5) w [truth (present == 0),value,dest] =
        some (.returned 5,⟨3,3,1⟩) := by rw [missing]; rfl
    exact seq test h
  · rw [ite_eq_right missing]
    have h : run (stop 5) w [truth (present == 0),value,dest] =
        some (.next w [value,dest],⟨1,2,1⟩) := by rw [beq_eq_false_iff_ne.mpr missing]; rfl
    exact seq test h

/-- The expected decoded interval from the first producer call through
the end of the query loop. Indices are absolute Wasm function indices.
The comparison of the entire interval fixes the two entry sites. -/
def interval (s : Spec) (arguments : List Nat) (producer middle lookup base : Nat) :
    List Segment :=
  [⟨arguments.map Op.get,.call producer⟩,
   ⟨handoff s middle,.block⟩,
   ⟨[],.loop⟩,
   ⟨[.get 0,.get middle,.bin .eq],.jumpIf 1⟩,
   ⟨visit s,.load 2 (4*base)⟩,
   ⟨[],.call lookup⟩,
   ⟨response,.store 2 (4*base)⟩,
   ⟨[.get 0,.const (BitVec.ofNat 32 s.stride),.bin .add,.set 0],.jump 0⟩,
   ⟨[],.close⟩,⟨[],.close⟩]

end Lorenz.Plugin.Lookup.Guards
