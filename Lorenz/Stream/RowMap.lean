import Lorenz.Stream.RowFold
import Lorenz.Stream.Append

/-!
# Validate and map fixed-width records

A partial record invalidates the input before any visit. A bad record
stops the scan and leaves the converted prefix in scratch. The result
word distinguishes that prefix from a complete conversion.
-/
namespace Lorenz.Stream
open Scalar Fold

namespace Rows

abbrev Triple := Word × Word × Word

def words (p : Triple) : List Word := [p.1, p.2.1, p.2.2]

def triples : List Word → List Triple
  | r :: g :: b :: rest => (r,g,b) :: triples rest
  | _ => []

theorem triples_length : ∀ xs, (triples xs).length = xs.length / 3
  | r :: g :: b :: rest => by
    rw [triples, List.length_cons, triples_length rest]
    simp only [List.length_cons]
    omega
  | [] | [_] | [_,_] => by simp [triples]

theorem triples_pack : ∀ xs, xs.length % 3 = 0 → (triples xs).flatMap words = xs
  | r :: g :: b :: rest, h => by
    simp only [List.length_cons] at h
    rw [triples, List.flatMap_cons, triples_pack rest (by omega)]
    rfl
  | [], _ => rfl
  | [_], h | [_,_], h => by simp at h

end Rows

namespace RowMap
variable {α : Type}

abbrev State := Word × List Word

def Holds (valid : String) (e : Env) (s : Sink) (v : State) : Prop :=
  e valid = v.1 ∧ s.data = v.2

def step (convert : α → Option (List Word)) (v : State) (_ : Nat) (p : α) : State × Bool :=
  match convert p with
  | some out => ((v.1, out.reverse ++ v.2), false)
  | none => ((0, v.2), true)

def result (convert : α → Option (List Word)) : List α → List Word × Word
  | [] => ([], 1)
  | p :: ps =>
    match convert p with
    | some out => (out ++ (result convert ps).1, (result convert ps).2)
    | none => ([], 0)

theorem folded (convert : α → Option (List Word)) (ps : List α) (j : Nat) (acc : List Word) :
    foldRows (step convert) j (1,acc) ps =
      ((result convert ps).2, (result convert ps).1.reverse ++ acc) := by
  induction ps generalizing j acc with
  | nil => rfl
  | cons p ps ih =>
    rw [foldRows, result, step]
    cases convert p with
    | none => rfl
    | some out =>
      simpa [List.reverse_append, List.append_assoc] using ih (j+1) (out.reverse ++ acc)

/-- Include initialization and publication of the validity flag. Only
the number of fields is used by the shape check. -/
def program (valid : String) (depth : Nat) (keys : List String) (visit : Block) : Block :=
  .seq (.seq (.seq .skip (.step (.assign valid (.lit 1)))) (Rows.scan depth 0 keys none visit))
    (.step (.assign "$result" (.var valid)))

def body (reader valid : String) (depth : Nat) (keys : List String) (visit : Block) : Block :=
  Rows.protect [reader] [(0,keys)] (program valid depth keys visit)

variable {reader valid : String} {depth : Nat} {keys : List String} {visit : Block}
  {fields : α → List Word} {convert : α → Option (List Word)}

theorem run (f : Func) (checked : f.body = body reader valid depth keys visit)
    (readers : f.readers = [reader]) (params : f.params = [])
    (xs : List Word) (small : xs.length < 2^32)
    (rows : List α) (packed : xs.length % keys.length = 0 → rows.flatMap fields = xs)
    (positive : 0 < keys.length) (fits : keys.length < 2^32)
    (width : ∀ p, (fields p).length = keys.length)
    (safe : rowSafe depth 0 keys none visit = true)
    (fresh : valid ≠ "$row" ++ toString depth)
    (one : ImplementsRows [xs] keys none visit fields (Holds valid) (step convert)) :
    f.run [xs] [] = if xs.length % keys.length = 0 then result convert rows else ([],0) := by
  let start := Frame.start [reader] [] [xs] []
  have sized : Rows.Sized [reader] [(0,keys)] [xs] start := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨?_,fits⟩
    simpa [start, Frame.start, Frame.env, Rows.lengthKey, readAt] using Nat.mod_eq_of_lt small
  have shape : Rows.aligned [xs] [(0,keys)] = (xs.length % keys.length == 0) := by
    change ((xs.length % keys.length == 0) && true) = _
    simp
  rw [Func.run, Func.pass, Func.start, checked, readers, params]
  change ((exec [xs] (body reader valid depth keys visit) start).output.reverse,
    (exec [xs] (body reader valid depth keys visit) start).env "$result") = _
  rw [body, Rows.protect_exec sized (by simp), shape]
  simp only [beq_iff_eq]
  split
  next full =>
    let s := start.write valid 1
    have init : Holds valid s.env s.sink (1,[]) := by
      exact ⟨by simp [s, Frame.env_write],rfl⟩
    have hide : ∀ (u : Frame) x v, Holds valid u.env u.sink v →
        Holds valid (u.write ("$row" ++ toString depth) x).env u.sink v := by
      rintro u x v ⟨ok,data⟩
      exact ⟨by rw [Frame.env_write, ite_eq_right fresh, ok],data⟩
    have scan := scannedRows one depth 0 rows (packed full).symm small
      positive width safe hide s rfl init
    rw [folded] at scan
    let t := exec [xs] (Rows.scan depth 0 keys none visit) s
    have word : t.env valid = (result convert rows).2 := scan.1.1
    have out : t.output = (result convert rows).1.reverse := scan.1.2.trans (List.append_nil _)
    have done : exec [xs] (program valid depth keys visit) start =
        t.write "$result" (t.env valid) := by
      have closed : (Rows.scan depth 0 keys none visit).exits = false := rfl
      simp only [program, exec_seq, exec_step, exec_skip, Act.apply, closed, Block.exits,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl
    simp [done, Frame.env_write, output_write, word, out]
  next => rfl

end RowMap
end Lorenz.Stream
