import Lorenz.Stream.Precheck
import Lorenz.Stream.Rows
import Lorenz.Stream.Preserve

/-! The per-bin transition. Validation inspects only the bin. The
decision to emit a shortage also depends on the immutable holds reader
and level. A match breaks the nested scan without stopping the outer one. -/
namespace Lorenz.Library.Booking.Visit
open Lorenz.Stream Lorenz.Stream.Fold Scalar
open Validation (Mode)

def keys := ["b.sku","b.onHand","b.reserved"]

def reject : Block :=
  .seq (.seq .skip (.step (.assign "valid" (.lit 0)))) (.step .stop)

def outside (x : String) : Expr :=
  .bin .bor (.bin .eq (.var x) (.lit 0)) (.bin .gt (.var x) (.lit 65535))

def check : Block :=
  let stock := Expr.var "b.onHand"
  let bad := Expr.bin .bor (.bin .bor (outside "b.sku") (.bin .gt stock (.lit 65535)))
    (.bin .gt (.var "b.reserved") stock)
  .seq .skip (.branch (.cond bad) reject .skip)

def binder (m : Mode) := if m = .fused then "h" else "sku"

def found (m : Mode) : Block :=
  let stop := Block.seq (.seq .skip (.step (.assign "blocked" (.lit 1)))) (.step .stop)
  .seq .skip (.branch (.cond (.bin .eq (.var (binder m)) (.var "b.sku"))) stop .skip)

def search (m : Mode) : Block := .scan (.each 1 (binder m)) (found m)

def issue : Block :=
  .seq (.seq .skip (.step (.emit (.var "b.sku"))))
    (.step (.emit (.bin .sub (.var "level") (.var "available"))))

def shortage (m : Mode) : Block :=
  let init := Block.seq .skip (.step (.assign "blocked" (.lit 0)))
  let ifFree := Block.branch (.cond (.bin .eq (.var "blocked") (.lit 0))) issue .skip
  .seq (.seq init (search m)) ifFree

def process (m : Mode) (before : Block) : Block :=
  let stock := Expr.bin .sub (.var "b.onHand") (.var "b.reserved")
  let low := Expr.bin .lt (.var "available") (.var "level")
  .seq (.seq before (.step (.assign "available" stock))) (.branch (.cond low) (shortage m) .skip)

def body : Mode → Block
  | .check => check
  | .fused => process .fused check
  | .process => process .process .skip

private def Looking (sku : Word) (out : Sink) (e : Env) (s : Sink) (blocked : Bool) : Prop :=
  e "b.sku" = sku ∧ s = out ∧ e "blocked" = flag blocked

private def matchKey (sku : Word) (blocked : Bool) (x : Word) : Bool × Bool :=
  (blocked || x == sku, x == sku)

open scoped Fold.Steps in
private theorem find (rs : Readers) (m : Mode) (sku : Word) (out : Sink) :
    ImplementsUntil rs (binder m) (found m) (Looking sku out) (matchKey sku) := by
  rintro f b x k live ⟨key,sink,old⟩
  have first : "b.sku" ≠ binder m := by cases m <;> decide
  have second : "blocked" ≠ binder m := by cases m <;> decide
  by_cases eq : x = sku <;>
    simp [found,Looking,matchKey,first,second,key,sink,old,flag,eq,live]

private theorem member (sku : Word) (xs : List Word) :
    foldUntil (matchKey sku) false xs = xs.contains sku := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = sku
    · simp [foldUntil,matchKey,eq]
    · simp [foldUntil,matchKey,beq_eq_false_iff_ne.mpr eq,ih,Ne.symm eq]

theorem search_exec (rs : Readers) (m : Mode) (f : Frame)
    (live : f.stopped = false) (empty : f.env "blocked" = 0) :
    let t := exec rs (search m) f
    t.env "blocked" = flag ((readAt rs 1).contains (f.env "b.sku")) ∧
    t.sink = f.sink ∧ t.cursors = f.cursors ∧ t.stopped = false ∧
    t.env "b.sku" = f.env "b.sku" ∧ t.env "level" = f.env "level" ∧
    t.env "available" = f.env "available" := by
  have h := scannedUntil (find rs m (f.env "b.sku") f.sink) 1 f 0
    (a := false) live ⟨rfl,rfl,empty⟩
  rw [member] at h
  exact ⟨h.1.2.2,h.1.2.1,h.2.1,h.2.2,h.1.1,
    Block.env_eq "level" (search m) rs f (by cases m <;> decide),
    Block.env_eq "available" (search m) rs f (by cases m <;> decide)⟩

def emit (rs : Readers) (level sku available : Word) (out : List Word) : List Word :=
  if (readAt rs 1).contains sku then out else (level - available) :: sku :: out

private theorem shortage_exec (rs : Readers) (m : Mode) (f : Frame)
    (live : f.stopped = false) :
    let t := exec rs (shortage m) f
    t.sink.data = emit rs (f.env "level") (f.env "b.sku") (f.env "available") f.sink.data ∧
    t.cursors = f.cursors ∧ t.stopped = false := by
  let s := f.write "blocked" 0
  obtain ⟨blocked,sink,cursors,done,key,level,available⟩ := search_exec rs m s live
    (by simp [s,Frame.env_write])
  simp only [shortage,issue,exec_seq,exec_skip,exec_step,Act.apply,Block.exits,exec_if,
    Expr.eval,Expr.run,Bin.eval,Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false,
    ← show s = f.write "blocked" 0 from rfl,blocked,sink,cursors,done,key,level,available,env_mk]
  have sku : f.env "b.sku" = s.env "b.sku" := by simp [s,Frame.env_write]
  rw [sku]
  cases h : (readAt rs 1).contains (s.env "b.sku") <;>
    simp only [emit,h] <;> simp [sink,cursors,done,flag] <;>
    simp [s,Frame.env_write,sink_write,cursors_write]

def invalid (sku stock reserved : Word) : Bool :=
  (flag (sku == 0) ||| flag (sku > 65535) ||| flag (stock > 65535) |||
    flag (reserved > stock)) != 0

def report (rs : Readers) (level sku stock reserved : Word) (out : List Word) : List Word :=
  if stock - reserved < level then emit rs level sku (stock - reserved) out else out

private theorem test (rs : Readers) (f : Frame) :
    exec rs check f =
      if invalid (f.env "b.sku") (f.env "b.onHand") (f.env "b.reserved")
      then {(f.write "valid" 0) with stopped := true} else f := by
  simp only [check,outside,reject,exec_seq,exec_if,exec_step,exec_skip,Block.exits,
    Bool.false_or,Bool.false_and,Bool.false_eq_true,ite_false,Expr.eval,Expr.run,Bin.eval,
    Act.apply]
  rfl

private theorem work (rs : Readers) (m : Mode) (f : Frame) (live : f.stopped = false) :
    let t := exec rs (process m .skip) f
    t.sink.data = report rs (f.env "level") (f.env "b.sku") (f.env "b.onHand")
      (f.env "b.reserved") f.sink.data ∧ t.cursors = f.cursors ∧ t.stopped = false := by
  let a := f.env "b.onHand" - f.env "b.reserved"
  let s := f.write "available" a
  have fact := shortage_exec rs m s live
  have equal : s.env "available" = a := by simp [s,Frame.env_write]
  have lvl : s.env "level" = f.env "level" := by simp [s,Frame.env_write]
  have sku : s.env "b.sku" = f.env "b.sku" := by simp [s,Frame.env_write]
  simp only [process,exec_seq,exec_if,exec_skip,exec_step,Block.exits,Bool.false_or,
    Bool.false_and,Bool.false_eq_true,ite_false,Act.apply,Expr.eval,Expr.run,Bin.eval,
    ← show s = f.write "available" (f.env "b.onHand" - f.env "b.reserved") from rfl,
    equal,lvl]
  rw [equal,lvl,sku] at fact
  by_cases low : a < f.env "level"
  · simpa [report,flag,← show a = f.env "b.onHand" - f.env "b.reserved" from rfl,low] using! fact
  · simp [report,flag,← show a = f.env "b.onHand" - f.env "b.reserved" from rfl,low]
    exact ⟨rfl,rfl,live⟩

private theorem combined (rs : Readers) (m : Mode) (f : Frame) (live : f.stopped = false) :
    exec rs (process m check) f =
      if invalid (f.env "b.sku") (f.env "b.onHand") (f.env "b.reserved")
      then {(f.write "valid" 0) with stopped := true} else exec rs (process m .skip) f := by
  have exits : check.exits = true := rfl
  simp only [process,exec_seq,exits,Block.exits,exec_skip,test]
  split <;> simp [exec_step,Act.apply,stopped_write,live]

def fail (m : Mode) (sku stock reserved : Word) : Bool :=
  decide (m ≠ .process) && invalid sku stock reserved

theorem body_exec (rs : Readers) (m : Mode) (f : Frame) (live : f.stopped = false) :
    let t := exec rs (body m) f
    let invalid := fail m (f.env "b.sku") (f.env "b.onHand") (f.env "b.reserved")
    t.cursors = f.cursors ∧ t.stopped = invalid ∧
    t.env "valid" = (if invalid then 0 else f.env "valid") ∧
    t.sink.data = if invalid || decide (m = .check) then f.sink.data else
      report rs (f.env "level") (f.env "b.sku") (f.env "b.onHand") (f.env "b.reserved")
        f.sink.data := by
  obtain ⟨out,cursors,done⟩ := work rs m f live
  have keep := Block.env_eq "valid" (process m .skip) rs f (by cases m <;> decide)
  by_cases bad : invalid (f.env "b.sku") (f.env "b.onHand") (f.env "b.reserved") = true <;>
    cases m <;>
    simp [body,test,combined rs _ f live,fail,bad,live,env_mk,
      cursors_write,sink_write,Frame.env_write,out,cursors,done,keep]

end Lorenz.Library.Booking.Visit
