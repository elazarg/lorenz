import Proofs.PayoutFold
import Proofs.PayoutEq

/-!
# Both checked providers refine the same pair recursion

Use `run` with a linked provider's reader, parameter and body equations.
`source_run` checks the two standalone libraries directly. Neither theorem
assumes that a word sum fits or that the lists have even lengths.
-/
namespace Lorenz.Library.Payout
open Lorenz.Stream Lorenz.Stream.Fold Scalar Batch

private def start (fast : Bool) (f : Frame) : Frame :=
  let n := f.env "len(batch)"
  let p := f.env "len(policy)"
  let valid := if fast then flag (((n ||| p) &&& 1) == 0)
    else flag ((n &&& 1) == 0) &&& flag ((p &&& 1) == 0)
  let b := (f.write "valid" valid).write "position" 0
  let c := if fast then b.write "left" (b.env "control") else b.write "total" 0
  (c.write "first" 0).write "sum" 0

private def report (fast : Bool) (t : Frame) : Word :=
  let ok := if fast then t.env "left" == 0 else t.env "total" == t.env "control"
  t.env "valid" &&& flag ok

private theorem execute (fast : Bool) (rs : Readers) (f : Frame) :
    exec rs (if fast then once else original) f =
      let t := exec rs (.scan (.each 0 "x") (outer fast)) (start fast f)
      t.write "$result" (report fast t) := by
  cases fast <;>
    simp only [once,original,Bool.false_eq_true,ite_false,ite_true,
      exec_seq,exec_skip,exec_step,Block.exits,Act.apply,Expr.eval,Expr.run,Bin.eval,
      Bool.false_or,Bool.false_and] <;> rfl

private def input (batch policy : List Word) (control : Word) :=
  Frame.start ["batch","policy"] ["control"] [batch,policy] [control]

private theorem low_bit (n : Nat) :
    (BitVec.ofNat 32 n &&& 1#32 = 0#32) ↔ n % 2 = 0 := by
  rw [even_iff,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]

private theorem ready (fast : Bool) (batch policy : List Word) (control : Word) :
    let t := start fast (input batch policy control)
    RepresentsAccount fast control t.env t.sink (initial batch policy control) := by
  let f := input batch policy control
  have b : f.env "len(batch)" = BitVec.ofNat 32 batch.length := rfl
  have p : f.env "len(policy)" = BitVec.ofNat 32 policy.length := rfl
  have c : f.env "control" = control := rfl
  change RepresentsAccount fast control (start fast f).env _ _
  cases fast <;> by_cases evenB : batch.length % 2 = 0 <;> by_cases evenP : policy.length % 2 = 0
  all_goals
    simp [initial,start,RepresentsAccount,Frame.env_write,flag,b,p,c,
      BitVec.and_or_distrib_right,BitVec.or_eq_zero_iff,low_bit,evenB,evenP]
    rfl

private theorem result (fast : Bool) (control : Word) (t : Frame) (a : Account)
    (h : RepresentsAccount fast control t.env t.sink a) :
    report fast t = (a.valid &&& flag (a.left == 0)) := by
  obtain ⟨_,valid,balance,ctrl,_⟩ := h
  cases fast with
  | true =>
    change t.env "left" = a.left at balance
    simp [report,valid,balance]
  | false =>
    change control - t.env "total" = a.left at balance
    have zero : t.env "total" = control ↔ a.left = 0#32 := by
      constructor
      · intro eq
        rw [← balance,eq,BitVec.sub_self]
      · intro done
        have back := BitVec.sub_add_cancel control (t.env "total")
        simpa [balance,done] using back
    simp [report,valid,ctrl,flag,zero]

/-- The exact sink and return word on every input. The original may
continue writing after validation has failed. -/
theorem pass (fast : Bool) (f : Func) (rd : f.readers = ["batch","policy"])
    (ps : f.params = ["control"]) (body : f.body = if fast then once else original)
    (batch policy : List Word) (control : Word) :
    let t := (f.pass [batch,policy] [control]).1
    let a := simulate fast batch policy control
    t.sink = a.sink ∧ t.env "$result" = (a.valid &&& flag (a.left == 0)) := by
  let i := start fast (input batch policy control)
  let t := exec [batch,policy] (.scan (.each 0 "x") (outer fast)) i
  have live : i.stopped = false := by cases fast <;> rfl
  have inv : RepresentsAccount fast control t.env t.sink (simulate fast batch policy control) :=
    (scannedUntil (outer_visit fast batch policy control) 0 i 0 live
      (ready fast batch policy control)).1
  unfold Func.pass Func.start
  rw [exec_eq,rd,ps,body,execute]
  have ⟨_,_,_,_,_,_,sink⟩ := inv
  exact ⟨sink,result fast control t _ inv⟩

theorem run (fast : Bool) (f : Func) (rd : f.readers = ["batch","policy"])
    (ps : f.params = ["control"]) (body : f.body = if fast then once else original)
    (batch policy : List Word) (control : Word) :
    let r := f.run [batch,policy] [control]
    (if r.2 != 0 then some r.1 else none) = payout fast batch policy control := by
  obtain ⟨sink,ok⟩ := pass fast f rd ps body batch policy control
  simp only [Func.run,Frame.output,sink,ok,← simulated,settle]

/-- No assumptions about successful parsing or the provider signature. -/
theorem source_run (fast : Bool) :
    ∃ f, Named.embeddedStream (if fast then onceSource else source) "payout" = some f ∧
      ∀ (batch policy : List Word) (control : Word),
        let r := f.run [batch,policy] [control]
        (if r.2 != 0 then some r.1 else none) = payout false batch policy control := by
  have parsed_ok : parsed (if fast then onceSource else source) =
      some (if fast then once else original) := by
    cases fast
    · exact original_ok
    · exact once_ok
  unfold parsed at parsed_ok
  cases src : Named.embeddedStream (if fast then onceSource else source) "payout" with
  | none => simp [src,guard] at parsed_ok
  | some f =>
    simp [src,guard] at parsed_ok
    split at parsed_ok
    · rename_i signature
      obtain ⟨⟨readers,params⟩,_⟩ := signature
      have body := Option.some.inj parsed_ok
      refine ⟨f,rfl,?_⟩
      intro batch policy control
      refine (run fast f readers params body batch policy control).trans ?_
      cases fast
      · rfl
      · exact payout_eq batch policy control
    · contradiction

end Lorenz.Library.Payout
