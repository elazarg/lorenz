import Proofs.AllowanceRowsScan
import Proofs.AllowanceModel

/-! A running total for each of the first two payees, a precomputed
total for every subsequent payee. The output is in publication order. -/
namespace Lorenz.Library.Allowance.Slots
open Scalar Payout.Batch Lorenz.Stream.Fold

structure State where
  left : Word
  a : Word
  b : Word
  out : List Word

def initial (control : Word) : State := ⟨control,0,0,[]⟩

def addAt (out : List Word) (i : Nat) (x : Word) :=
  out.set i (out[i]?.getD 0 + x)

def record (batch : List Word) (s : State) (j : Nat) (key x : Word) : State :=
  if j = 0 then {s with a := key, b := key, out := s.out ++ [key,x,0]}
  else if key = s.a then {s with out := addAt s.out 1 x}
  else if s.b = s.a then {s with b := key, out := s.out ++ [key,x,0]}
  else if key = s.b then {s with out := addAt s.out 4 x}
  else if firstAt key (Records.pos j) 0 batch then {s with out := s.out ++ [key,amount key batch,0]}
  else s

def step (batch : List Word) (s : State) (j : Nat) (row : Word × Word) : State × Bool :=
  let (key,x) := row
  if x ≠ 0 ∧ x ≤ s.left then
    (record batch {s with left := s.left - x} j key x,false)
  else ({s with left := 1},true)

def settle (s : State) := if s.left = 0 then some s.out else none

end Lorenz.Library.Allowance.Slots
