import Lorenz.Owner.Retry
import Lorenz.Owner.Apply

/-!
# A typed call that reads the owner's existing words

A pass can replace an input in place or produce a tentative new owner.
Keep the checkpoint visible to the width proof. The source path explains
the delivered data and the complete gate receipt, including retries.
-/
namespace Lorenz.Owner
open Scalar Static Store Loan.Measured

inductive Change where
  | direct (b : Stream.Block)
  | speculative (pass post : Stream.Block)

def Change.body : Change → Stream.Block
  | .direct b => b
  | .speculative a b => .seq a b

def Change.retains : Change → Bool
  | .direct _ => false
  | .speculative .. => true

def footer (retain : Bool) (xs : List Scalar.Word) :=
  if retain then readChoice xs else readFooter

def Change.width (readers params : List String) (c : Change) :
    Stream.Width readers params c.body :=
  match c with
  | .direct b => .structural _ _ b
  | .speculative a b => Stream.checkpointWidth readers params a b

def Paths.change (n : Quantity) (prior : Charges) (paths : Paths) : Option Change :=
  match paths.route n prior with
  | some b => some (.direct b)
  | none => (paths.retry n prior).map (fun (a,b) => .speculative a b)

theorem Paths.change_ok {xs : List Scalar.Word} {s : Stream.Frame} {n : Quantity}
    (len : ∀ v : Env, (∀ k, safeName k → v k = s.env k) → n.eval v = xs.length)
    (empty : fetch s.env = fun _ => 0)
    (input : s.env "len(input)" = BitVec.ofNat 32 xs.length)
    (live : s.stopped = false) (start : s.output = []) (mark : s.sink.mark = 0)
    (paths : Paths) (prior : Charges) {c : Change} (ok : paths.change n prior = some c) :
    Routed xs s prior paths c.body (footer c.retains xs) := by
  unfold change at ok
  split at ok
  · rename_i h
    cases ok
    exact paths.route_ok len empty input live start prior h
  · obtain ⟨⟨a,b⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact paths.retry_ok len empty input live start mark prior h

def changes (p : Plan) (keys : List String) (limit : Nat) : Option Change :=
  let n := size limit
  let prior := staging n
  let space := (Space.start (.read (.var "$space"))).after prior.cells
  (p.paths n (initial keys) space).prune.change n prior

def transform (b : Change) (keys : List String) (limit : Nat) : Plugin.Entry where
  provider := {
    name := "owner"
    target := "$out"
    readers := ["input"]
    params := params keys
    returnsWord := true
    body := b.body
    work := .structural _ _ _
    output := Change.width _ _ b }
  limit := limit
  positive := Nat.zero_lt_one
  returns := rfl

private theorem fresh (keys : List String) (safe : keys.all safeName)
    (xs args : List Scalar.Word) (fuel space depth : Scalar.Word)
    (arity : keys.length = args.length) :
    fetch (register keys xs fuel space depth args) = fun _ => 0 := by
  funext j
  let ps := (params keys).zip (fuel::space::depth::args) ++ [("len(input)",BitVec.ofNat 32 xs.length)]
  have pub : ∀ k ∈ params keys ++ ["len(input)"], safeName k := by
    rw [List.all_eq_true] at safe
    intro k mem
    simp only [params,List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | h | rfl
    all_goals first | decide | exact safe _ h
  have miss : ps.lookup (slot j) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro q mem
    have count : (params keys).length ≤ (fuel::space::depth::args).length := by simp [params,arity]
    have bound : q.1 ∈ ps.map Prod.fst := List.mem_map_of_mem mem
    rw [show ps.map Prod.fst = params keys ++ ["len(input)"] by
      simp [ps,List.map_fst_zip count]] at bound
    exact bne_iff_ne.mpr (Ne.symm (safeName_ne_slot (pub _ bound) j))
  change (ps.lookup (slot j)).getD 0 = 0
  rw [miss]
  rfl

private theorem initial_eq (xs : List Scalar.Word) {v w : Env}
    (same : ∀ k, safeName k → v k = w k) (μ : Rewrite)
    (keys : List String) (safe : keys.all safeName) :
    (initial keys).eval xs v μ = (initial keys).eval xs w := by
  have eq : (initialWords keys).eval xs v μ = (initialWords keys).eval xs w := by
    induction keys with
    | nil => rfl
    | cons k keys ih =>
      obtain ⟨hk,hks⟩ := Bool.and_eq_true_iff.mp safe
      simp only [initialWords,Symbol.eval,Quantity.eval_read,Expr.eval,Expr.run,same k hk,ih hks]
  simp only [initial,Symbol.eval,eq]
  rfl

theorem Witness.offer_transform {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code)
    {keys : List String} {limit : Nat} {b : Change}
    (generated : changes w.plan keys limit = some b) (unique : Distinct keys)
    (safe : keys.all safeName)
    (xs : List Scalar.Word) (limit_ok : xs.length ≤ limit) (fits : xs.length < 2^32)
    (args : List Scalar.Word) (arity : keys.length = args.length)
    (a : α) (packed : i.view a = .pair (bufferSize.view (.ofList xs)) (wordView args))
    (fuel space depth : Scalar.Word) :
    Returns ((transform b keys limit).offer [xs] (fuel::space::depth::args))
      ((staged code xs.length a ⟨fuel.toNat,space.toNat,depth.toNat⟩).map (observeResult j))
      (footer b.retains xs) := by
  let s := Stream.Frame.start ["input"] (params keys) [xs] (fuel::space::depth::args)
  obtain ⟨money,input,data⟩ := loaded xs fuel space depth unique arity
  have len (v : Env) (same : ∀ k, safeName k → v k = s.env k) :
      (size limit).eval v = xs.length :=
    read_size v limit_ok fits ((same "len(input)" (by decide)).trans input)
  have clear := fresh keys safe xs args fuel space depth arity
  unfold changes at generated
  dsimp only at generated
  obtain ⟨v,μ,r,same,pick,wire⟩ :=
    Paths.change_ok len clear input rfl rfl rfl _ _ generated
  have view := ((initial_eq xs same μ keys safe).trans data).trans packed.symm
  have budget : grant v = ⟨fuel.toNat,space.toNat,depth.toNat⟩ := by
    rw [← money]
    change grant v = grant s.env
    simp only [grant,same "$fuel" (by decide),same "$space" (by decide),same "$depth" (by decide)]
  rw [Paths.pick_prune] at pick
  have step := Plan.paths_ok (len _ same) w.plan _ _ pick
  have paid := staging_ok (len _ same)
  have balance : ((Space.start (.read (.var "$space"))).after
      (staging (size limit)).cells).eval v = space.toNat - (xs.length+1) := by
    rw [Space.eval_after,Space.eval_start]
    change ((Charges.eval (staging (size limit)) v).cells.remaining (grant v).cells) = _
    rw [paid,budget]
    simp only [stage,Demand.remaining,Demand.ofGate]
    omega
  rw [view,balance] at step
  rw [budget,paid] at wire
  rw [← w.staged_result a _ _ _ step]
  exact wire

end Lorenz.Owner
