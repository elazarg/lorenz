import Lorenz.Plugin.Lookup.Spec
import Lorenz.Plugin.Delivery.Protocol

/-! On success a lookup replaces one field per record in order.
Replies are observations of one synchronous snapshot. The trace keeps
every attempted call, including the one that interrupted the scan. -/
namespace Lorenz.Plugin.Lookup
open Scalar

inductive Reply where
  | found (value : Word)
  | missing
  | abort
  deriving Repr, DecidableEq

abbrev Host := Word → Reply

structure Query where
  key : Word
  reply : Reply
  deriving Repr, DecidableEq

inductive Stop where
  | malformed
  | exhausted
  | missing
  | abort
  deriving Repr, DecidableEq

def Stop.status : Stop → Option Nat
  | .malformed => some 1
  | .exhausted => some 2
  | .missing => some 5
  | .abort => none

inductive Result (α : Type) where
  | done (value : α)
  | stop (why : Stop)
  deriving Repr, DecidableEq

structure Scan (α : Type) where
  queries : List Query
  result : Result α
  deriving Repr, DecidableEq

def Scan.remaining (r : Scan α) (calls : Nat) := calls - r.queries.length

def Scan.record (q : Query) (r : Scan α) : Scan α := {r with queries := q :: r.queries}

def Scan.prepend (xs : List Word) (r : Scan (List Word)) : Scan (List Word) :=
  match r.result with
  | .done ys => ⟨r.queries,.done (xs ++ ys)⟩
  | .stop why => ⟨r.queries,.stop why⟩

def rows (s : Spec) (host : Host) : Nat → List Word → Nat → Scan (List Word)
  | 0, _, _ => ⟨[],.done []⟩
  | _+1, _, 0 => ⟨[],.stop .exhausted⟩
  | n+1, xs, c+1 =>
    let key := xs[s.key]?.getD 0
    match host key with
    | .missing => ⟨[⟨key,.missing⟩],.stop .missing⟩
    | .abort => ⟨[⟨key,.abort⟩],.stop .abort⟩
    | .found v =>
      let row := (xs.take s.stride).set s.slot v
      ((rows s host n (xs.drop s.stride) c).prepend row).record ⟨key,.found v⟩

def fill (s : Spec) (host : Host) (xs : List Word) (calls : Nat) : Scan (List Word) :=
  if s.valid xs.length then rows s host (xs.length / s.stride) xs calls
  else ⟨[],.stop .malformed⟩

end Lorenz.Plugin.Lookup
