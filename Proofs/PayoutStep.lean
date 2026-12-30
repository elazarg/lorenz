import Proofs.PayoutBatch

/-!
# Composing the actual nested scans at a payee ID

The two providers initialize the cap on opposite sides of the batch
scan. The original checks every key. The optimized source looks up the
policy only for a first occurrence, and can break the enclosing scan.
-/
namespace Lorenz.Library.Payout
open Lorenz.Stream Lorenz.Stream.Fold Scalar

def outer (fast : Bool) :=
  if fast then kernel_block ((bodies 0 "x" once).headD .skip)
  else kernel_block ((bodies 0 "x" original).headD .skip)

theorem outer_source (fast : Bool) :
    (parsed (if fast then onceSource else source)).map (bodies 0 "x") = some [outer fast] := by
  cases fast
  · rw [ite_eq_right (by decide), original_ok]; rfl
  · rw [ite_eq_left rfl, once_ok]; rfl

private def arm (isAmount : Bool) : Block → Block
  | .seq (.seq .skip (.branch _ a b)) _ => if isAmount then a else b
  | _ => .skip

def keyPart (fast : Bool) :=
  if fast then kernel_block (arm false (outer true))
  else kernel_block (arm false (outer false))

def amountPart (fast : Bool) :=
  if fast then kernel_block (arm true (outer true))
  else kernel_block (arm true (outer false))

theorem outer_eq (fast : Bool) :
  outer fast = .seq (.seq .skip (.branch
    (.cond (.bin .band (.var "position") (.lit 1))) (amountPart fast) (keyPart fast)))
    (.step (.assign "position" (.bin .add (.var "position") (.lit 1)))) := by
  cases fast <;> rfl

def prep (fast : Bool) (f : Frame) :=
  let b := (f.write "cursor" 0).write "same" 0
  let u := if fast then b else b.write "cap" 0
  (u.write "first" 1).write "sum" 0

def summarize (fast : Bool) (batch policy : List Word) (f : Frame) :=
  exec [batch,policy] (.scan (.each 0 "y") (batchVisit fast)) (prep fast f)

def setup (fast : Bool) (f : Frame) :=
  let t := f.write "field" 0
  if fast then t.write "cap" 0 else t

def lookup (fast : Bool) (batch policy : List Word) (f : Frame) :=
  exec [batch,policy] (.scan (.each 1 "y") (visit fast)) (setup fast f)

def invalid (sum cap : Word) : Bool := (flag (cap == 0) ||| flag (sum > cap)) != 0

def emit (f : Frame) (v : Word) : Frame := {f with sink := f.sink.push v}

def refuse (f : Frame) : Frame := { f.write "valid" 0 with stopped := true }

private theorem guard_abort (t : Frame) (live : t.stopped = false) (bad : Bool) :
    (let z := if bad then refuse t else t
     if z.stopped then z else emit z (z.env "x")) =
      if bad then refuse t else emit t (t.env "x") := by
  cases bad <;> simp [refuse,live]

theorem key_once (batch policy : List Word) (f : Frame) :
    exec [batch,policy] (keyPart true) f =
      let b := summarize true batch policy f
      if flag (b.env "first" == 1) != 0 then
        let t := lookup true batch policy b
        if invalid (t.env "sum") (t.env "cap") then refuse t else emit t (t.env "x")
      else b := by
  simp only [keyPart,ite_true,exec_seq,exec_skip,exec_if,exec_step,Block.exits,
    Act.apply,Expr.eval,Expr.run,Bin.eval,Bool.false_and,Bool.false_or,Bool.true_or,
    Bool.true_and,Bool.false_eq_true,ite_false]
  let b := summarize true batch policy f
  let t := lookup true batch policy b
  have live : t.stopped = false := rfl
  exact congrArg (fun g => if flag (b.env "first" == 1) != 0 then g else b)
    (guard_abort t live (invalid (t.env "sum") (t.env "cap")))

theorem key_original (batch policy : List Word) (f : Frame) :
    exec [batch,policy] (keyPart false) f =
      let b := summarize false batch policy f
      let t := lookup false batch policy b
      let u := if invalid (t.env "sum") (t.env "cap") then t.write "valid" 0 else t
      if u.env "first" != 0 then emit u (u.env "x") else u := by
  simp only [keyPart,Bool.false_eq_true,ite_false,exec_seq,exec_skip,exec_if,exec_step,Block.exits,
    Act.apply,Expr.eval,Expr.run,Bin.eval,Bool.false_and,Bool.false_or]
  rfl

open Batch

/-- Registers owned by the two scans and their initialization. -/
def scratch := ["cursor","same","first","sum","field","cap","y"]

private structure Totals (fast : Bool) (batch : List Word) (f t : Frame) : Prop where
  first : t.env "first" = flag (firstAt (f.env "x") (f.env "position") 0 batch)
  sum : fast = false ∨ t.env "first" = 1 → t.env "sum" = amount (f.env "x") batch
  sink : t.sink = f.sink
  cursors : t.cursors = f.cursors
  live : t.stopped = false
  rest : ∀ k, k ∉ scratch → t.env k = f.env k

private theorem summarized (fast : Bool) (batch policy : List Word) (f : Frame)
    (live : f.stopped = false) :
    let t := summarize fast batch policy f
    Totals fast batch f t ∧ (fast = false → t.env "cap" = 0) := by
  let u := prep fast f
  have live' : u.stopped = false := by cases fast <;> exact live
  have x : u.env "x" = f.env "x" := by cases fast <;> simp [u,prep,Frame.env_write]
  have pos : u.env "position" = f.env "position" := by cases fast <;> simp [u,prep,Frame.env_write]
  have setup : u.env "cursor" = 0 ∧ u.env "same" = 0 ∧ u.env "first" = 1 ∧ u.env "sum" = 0 := by
    cases fast <;> simp [u,prep,Frame.env_write]
  obtain ⟨cursor,same,first,sum⟩ := setup
  obtain ⟨eligible,total,unchanged,cursors,done,others⟩ :=
    batch_visit fast batch policy u 0 live' cursor same first sum
  rw [x,pos] at eligible
  rw [x] at total
  refine ⟨⟨eligible,total,unchanged.trans ?_,cursors.trans ?_,done,?_⟩,?_⟩
  · cases fast <;> rfl
  · cases fast <;> rfl
  · intro k out
    simp [scratch] at out
    refine (others k (by simp [locals,out])).trans ?_
    cases fast <;> simp [u,prep,Frame.env_write,out]
  · intro plain
    refine (others "cap" (by decide)).trans ?_
    simp [u,prep,plain,Frame.env_write]

private theorem priced (fast : Bool) (batch policy : List Word) (f : Frame)
    (live : f.stopped = false) :
    let t := lookup fast batch policy (summarize fast batch policy f)
    Totals fast batch f t ∧ t.env "cap" = (firstCap (f.env "x") policy).getD 0 := by
  let b := summarize fast batch policy f
  obtain ⟨a,old⟩ := summarized fast batch policy f live
  let u := setup fast b
  have x : u.env "x" = f.env "x" := by
    have h : b.env "x" = f.env "x" := a.rest _ (by decide)
    cases fast <;> simp [u,setup,Frame.env_write,h]
  have zero : u.env "cap" = 0 := by
    cases fast
    · simp [u,setup,b,Frame.env_write,old rfl]
    · rfl
  have ready : u.env "field" = 0 := by cases fast <;> simp [u,setup,Frame.env_write]
  have live' : u.stopped = false := by cases fast <;> exact a.live
  obtain ⟨cap,unchanged,cursors,done,others⟩ := policy_visit fast batch policy u 0 live' ready
  rw [x,zero] at cap
  have keep (k : String) (out : k ∉ ["y","same","cap","field"]) :
      (lookup fast batch policy b).env k = b.env k := by
    simp at out
    refine (others k (by cases fast <;> simp [localNames,out])).trans ?_
    cases fast <;> simp [u,setup,Frame.env_write,out]
  refine ⟨⟨(keep "first" (by decide)).trans a.first,?_,unchanged.trans ?_,
    cursors.trans ?_,done,?_⟩,cap⟩
  · intro needs
    refine (keep "sum" (by decide)).trans (a.sum ?_)
    rw [← keep "first" (by decide)]
    exact needs
  · cases fast <;> exact a.sink
  · cases fast <;> exact a.cursors
  · intro k out
    refine (keep k ?_).trans (a.rest k out)
    simp [scratch] at out
    simp [out]

private def conclude (fast own failed : Bool) (t : Frame) :=
  if fast && failed then refuse t
  else
    let u := if failed then t.write "valid" 0 else t
    if own then emit u (u.env "x") else u

private theorem old_finish (t : Frame) (own bad : Bool) (h : t.env "first" = flag own) :
    (let u := if bad then t.write "valid" 0 else t
     if u.env "first" != 0 then emit u (u.env "x") else u) = conclude false own bad t := by
  cases own <;> cases bad <;> simp [conclude,Frame.env_write,h,flag]

private theorem effect (fast : Bool) (batch policy : List Word) (f : Frame)
    (live : f.stopped = false) :
    let own := firstAt (f.env "x") (f.env "position") 0 batch
    let failed := (!fast || own) && invalid (amount (f.env "x") batch)
      ((firstCap (f.env "x") policy).getD 0)
    ∃ t, Totals fast batch f t ∧ exec [batch,policy] (keyPart fast) f =
      conclude fast own failed t := by
  let own := firstAt (f.env "x") (f.env "position") 0 batch
  let total := amount (f.env "x") batch
  let limit := (firstCap (f.env "x") policy).getD 0
  let b := summarize fast batch policy f
  let t := lookup fast batch policy b
  have facts : Totals fast batch f t ∧ t.env "cap" = limit := priced fast batch policy f live
  have agg : Totals fast batch f b := (summarized fast batch policy f live).1
  obtain ⟨h,cap⟩ := facts
  have chosen : b.env "first" = flag own := agg.first
  cases fast with
  | false =>
    refine ⟨t,h,?_⟩
    have sum : t.env "sum" = total := h.sum (.inl rfl)
    rw [key_original]
    exact (old_finish t own (invalid (t.env "sum") (t.env "cap")) h.first).trans
      (by rw [sum,cap]; rfl)
  | true =>
    have normal :
        exec [batch,policy] (keyPart true) f =
          if flag (b.env "first" == 1) != 0 then
            if invalid (t.env "sum") (t.env "cap") then refuse t else emit t (t.env "x")
          else b := key_once batch policy f
    cases present : own with
    | false =>
      refine ⟨b,agg,?_⟩
      change _ = conclude true own ((!true || own) && invalid total limit) b
      simp [normal,chosen,present,conclude,flag]
    | true =>
      refine ⟨t,h,?_⟩
      have sum : t.env "sum" = total := h.sum (.inr (h.first.trans (congrArg flag present)))
      change _ = conclude true own ((!true || own) && invalid total limit) t
      simp only [normal,chosen,present,sum,cap]
      cases invalid total limit <;> simp [conclude,flag]

/-- A first occurrence emits its key unless the optimized provider has
already aborted. The original rechecks duplicate keys too. Its scratch
sink can contain words even after validation has failed. -/
theorem key_correct (fast : Bool) (batch policy : List Word) (f : Frame) (k : Nat)
    (live : f.stopped = false) :
    let own := firstAt (f.env "x") (f.env "position") 0 batch
    let total := amount (f.env "x") batch
    let failed := (!fast || own) && invalid total ((firstCap (f.env "x") policy).getD 0)
    let u := (((keyPart fast).code [batch,policy]).run sem f k).1
    u.env "first" = flag own ∧ (own → u.env "sum" = total) ∧
      u.env "valid" = (if failed then 0 else f.env "valid") ∧
      u.stopped = (fast && failed) ∧ u.cursors = f.cursors ∧
      u.sink = (if own && !(fast && failed) then f.sink.push (f.env "x") else f.sink) ∧
      ∀ key, key ∉ "valid" :: scratch → u.env key = f.env key := by
  obtain ⟨t,h,eq⟩ := effect fast batch policy f live
  let own := firstAt (f.env "x") (f.env "position") 0 batch
  let total := amount (f.env "x") batch
  have first : t.env "first" = flag own := h.first
  have valid := h.rest "valid" (by decide)
  have x := h.rest "x" (by decide)
  have sum (yes : own) : t.env "sum" = total := h.sum (.inr (first.trans (congrArg flag yes)))
  rw [exec_eq,eq]
  dsimp only [own,total] at first sum ⊢
  generalize firstAt (f.env "x") (f.env "position") 0 batch = eligible at first sum ⊢
  generalize ((!fast || eligible) && invalid (amount (f.env "x") batch)
    ((firstCap (f.env "x") policy).getD 0)) = bad
  cases fast <;> cases eligible <;> cases bad <;>
    simp [conclude,refuse,emit,Frame.env_write,env_mk,cursors_write,
      h.sink,h.cursors,h.live,first,sum,valid,x,stopped_write,sink_write]
  all_goals
    intro key neq out
    simp [neq,h.rest key out]

end Lorenz.Library.Payout
