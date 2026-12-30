import Lorenz.Owner.Report
import Lorenz.Owner.Optimize

/-!
# A receipt after the initialized result

A scan can compute its own price while writing scratch. Publish the data
and eight receipt words together only if the source grant was sufficient.
-/
namespace Lorenz.Owner
open Scalar Stream.Fold

def readFooter (packet : List Word) : Option Observation :=
  let n := packet.length - 8
  decode (packet.take n) (packet.drop n)

def Returns (wire : Option (List Word)) (expected : Option Observation)
    (read : List Word → Option Observation := readFooter) : Prop :=
  wire.map read = expected.map some

theorem readFooter_append (ys h : List Word) (n : h.length = 8) :
    readFooter (ys ++ h) = decode ys h := by
  simp [readFooter,n]

def packet (t : Stream.Frame) : Option (List Word) :=
  if t.env "$result" != 0 then some t.output.reverse else none

theorem Script.append_packet (rs : Stream.Readers) (p : Script) (s : Stream.Frame)
    (live : s.stopped = false) :
    packet (exec rs p.body s) = (p.eval s.env).map (s.output.reverse ++ ·) := by
  have eq := Script.append rs p s live
  dsimp only at eq
  unfold packet
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
  cases p.eval s.env <;> rfl

private theorem header_length {n spare : Quantity} {tag : Tag} {u : Charges} {p : Script}
    (ok : record n spare [] tag u = some p) (v : Env) {h : List Word}
    (wire : p.eval v = some h) : h.length = 8 := by
  unfold record at ok
  dsimp only at ok
  split at ok
  · rename_i safe
    cases ok
    have paid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).2
    rw [authorize_ok paid] at wire
    split at wire
    · cases wire
      rfl
    · contradiction
  · contradiction

theorem receipt_ok {ys : List Word} {v : Env} {n : Quantity}
    (len : n.eval v = ys.length) (spare : Quantity) (tag : Tag)
    (u : Charges) {p : Script} (ok : record n spare [] tag u = some p) :
    Returns ((p.eval v).map (ys ++ ·))
      (if (u.eval v).Fits (grant v) then
        some (tag.pack (.pair (.atom (spare.eval v)) (.words ys)), u.eval v)
       else none) := by
  have agreement := record_ok len spare [] tag u ok
  unfold Returns
  unfold Reports at agreement
  rw [show Runs.eval [] v = [] from rfl,List.append_nil] at agreement
  cases wire : p.eval v with
  | none => rwa [wire] at agreement
  | some head =>
    rw [wire,Option.map_some] at agreement
    rw [Option.map_some,Option.map_some,readFooter_append _ _ (header_length ok _ wire)]
    exact agreement

theorem footer_ok {xs ys : List Word} (s : Stream.Frame)
    (h : s.stopped = false) (data : s.output.reverse = ys)
    {n : Quantity} (len : n.eval s.env = ys.length) (spare : Quantity) (tag : Tag)
    (u : Charges) {p : Script} (ok : record n spare [] tag u = some p) :
    Returns (packet (exec [xs] p.improve.body s))
      (if (u.eval s.env).Fits (grant s.env) then
        some (tag.pack (.pair (.atom (spare.eval s.env)) (.words ys)), u.eval s.env)
       else none) := by
  rw [Script.append_packet _ _ _ h,Script.improve_ok,data]
  exact receipt_ok len spare tag u ok

end Lorenz.Owner
