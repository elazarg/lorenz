import Lorenz.Owner.Visit
import Lorenz.Owner.Copy
import Lorenz.Owner.Paths

/-!
# A single scan or an unchanged return

The host always receives the whole array through this interface. A failed
reservation can select the unchanged pass, whose transport copies every
word without charging the source for a scan it never performed.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold Loan.Measured

inductive OutputPass where
  | unchanged
  | scan (q : Scan) (p : Loan.Measured q.func)

namespace OutputPass

def code : OutputPass → Stream.Block
  | .unchanged => copyInput
  | .scan q p => q.block p

theorem exits (a : OutputPass) : a.code.exits = false := by
  cases a with
  | unchanged => rfl
  | scan q p => exact q.block_exits p

def allowed (limit : Nat) : OutputPass → Bool
  | .unchanged => true
  | .scan q _ => decide (limit ≤ q.limit) && decide (q.ceiling < 2^32) && q.args.all Safe

def path (a : OutputPass) (out : Symbol) (u : Charges) : Paths :=
  match a with
  | .unchanged => .done out u
  | .scan q _ => .observe q (.done out u)

def accepts : OutputPass → Symbol → Bool
  | .unchanged, .words [] => true
  | .scan q _, .changed tail => q.tail == tail
  | _, _ => false

def data (xs : List Word) (μ : Rewrite) : OutputPass → List Word
  | .unchanged => xs
  | .scan q _ => μ.apply (xs ++ q.tail)

def width (n : Quantity) : OutputPass → Quantity
  | .unchanged => n
  | .scan q _ => n.add (.lit q.tail.length)

theorem width_ok {n : Quantity} {v : Env} {xs : List Word} (len : n.eval v = xs.length)
    (μ : Rewrite) (a : OutputPass) : (a.width n).eval v = (a.data xs μ).length := by
  cases a <;> simp [width,data,len,μ.size]

theorem accepts_ok (a : OutputPass) (xs : List Word) (v : Env) (μ : Rewrite) (b : Symbol)
    (ok : a.accepts b) : b.eval xs v μ = .words (a.data xs μ) := by
  unfold accepts at ok
  split at ok
  · simp [Symbol.eval,Runs.eval,data]
  · rw [← beq_iff_eq.mp ok]
    rfl
  · contradiction

theorem exec_ok (a : OutputPass) (out : Symbol) (u : Charges) (xs : List Word)
    (s : Stream.Frame) {limit : Nat} (len : xs.length ≤ limit)
    (ok : a.allowed limit) (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length) (live : s.stopped = false) :
    let t := exec [xs] a.code s
    ∃ μ : Rewrite, (a.path out u).pick t.env xs μ = some ⟨out,u⟩ ∧
      t.output.reverse = s.output.reverse ++ a.data xs μ ∧
      (∀ k, safeName k → t.env k = s.env k) ∧ t.stopped = false := by
  cases a with
  | unchanged => exact ⟨.keep,rfl,copy_exec xs s live⟩
  | scan q p =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨μ,paid,output,same,active⟩ := q.block_exec p xs s (Nat.le_trans len ok.1.1)
      ok.1.2 ok.2 empty input live
    refine ⟨μ,?_,output,same,active⟩
    simp only [path,Paths.pick,code,paid,ite_true]

end OutputPass
end Lorenz.Owner
