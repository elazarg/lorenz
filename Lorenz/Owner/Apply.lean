import Lorenz.Owner.Emit
import Lorenz.Owner.Finish

/-!
# Compile a witnessed procedure on one fresh owner

The caller supplies a dense array, three grants and the procedure's
word arguments. The compiler specializes to the interface and input
capacity. The payload and the grants remain runtime values.
-/
namespace Lorenz.Owner
open Scalar Static Store

def params (keys : List String) : List String := "$fuel" :: "$space" :: "$depth" :: keys

def initialWords : List String → Symbol
  | [] => .atom (.lit 0)
  | k::ks => .pair (.atom (.read (.var k))) (initialWords ks)

def wordView : List Scalar.Word → Fact.Tree
  | [] => .atom 0
  | w::ws => .pair (.atom w.toNat) (wordView ws)

def initial (keys : List String) : Symbol :=
  .pair (.pair (.atom (.lit 0)) (.words [])) (initialWords keys)

def size (limit : Nat) : Quantity := (Quantity.read (.var "len(input)")).cap limit

def planScript (p : Plan) (keys : List String) (limit : Nat) :=
  p.compile (size limit) (initial keys)

def register (keys : List String) (xs : List Scalar.Word)
    (fuel space depth : Scalar.Word) (args : List Scalar.Word) : Env :=
  (Stream.Frame.start ["input"] (params keys) [xs] (fuel::space::depth::args)).env

/-- Names of the implementation's private bindings are disjoint by
construction. Check all public bindings, including the implicit length. -/
def Distinct (keys : List String) := (params keys ++ ["len(input)"]).Nodup

instance (keys : List String) : Decidable (Distinct keys) := by unfold Distinct; infer_instance

private theorem lookup_word (ps : List (String × Scalar.Word))
    (unique : (ps.map Prod.fst).Nodup) (k : String) (x : Scalar.Word) (m : (k,x) ∈ ps) :
    (ps.lookup k).getD 0 = x := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp m with eq|h
    · cases eq; simp
    have ne : k ≠ a := fun e => unique.1 (e ▸ List.mem_map.mpr ⟨_,h,rfl⟩)
    simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih unique.2 h

private theorem words_loaded (keys : List String) (args : List Scalar.Word) (xs : List Scalar.Word)
    (v : Env) (arity : keys.length = args.length)
    (h : ∀ k w, (k,w) ∈ keys.zip args → v k = w) :
    (initialWords keys).eval xs v = wordView args := by
  induction keys generalizing args with
  | nil => cases args <;> simp_all [initialWords,wordView,Symbol.eval]
  | cons k ks ih =>
    cases args with
    | nil => simp at arity
    | cons w ws =>
      have get : v k = w := h k w (by simp)
      have tail := ih ws (by simpa using arity) (fun _ _ m => h _ _ (by simp [m]))
      simp [initialWords,wordView,Symbol.eval,tail,Expr.eval,Expr.run,get]

theorem loaded {keys : List String} {args : List Scalar.Word} (xs : List Scalar.Word)
    (fuel space depth : Scalar.Word) (unique : Distinct keys) (arity : keys.length = args.length) :
    let v := register keys xs fuel space depth args
    grant v = ⟨fuel.toNat,space.toNat,depth.toNat⟩ ∧
    v "len(input)" = BitVec.ofNat 32 xs.length ∧
    (initial keys).eval xs v = Fact.Tree.pair (bufferSize.view (.ofList xs)) (wordView args) := by
  let ps := (params keys).zip (fuel::space::depth::args) ++ [("len(input)",BitVec.ofNat 32 xs.length)]
  have nd : (ps.map Prod.fst).Nodup := by
    have count : (params keys).length ≤ (fuel::space::depth::args).length := by simp [params,arity]
    simpa [ps,List.map_fst_zip count,Distinct] using unique
  let v := register keys xs fuel space depth args
  have get : ∀ k w, (k,w) ∈ ps → v k = w := lookup_word ps nd
  have h := words_loaded keys args xs v arity (fun _ _ m => get _ _ (by simp [ps,params,m]))
  refine ⟨?_,get _ _ (by simp [ps]),?_⟩
  · change grant v = _
    simp [grant, get "$fuel" fuel (by simp [ps,params]), get "$space" space (by simp [ps,params]),
      get "$depth" depth (by simp [ps,params])]
  · change (initial keys).eval xs v = _
    simp [initial,Symbol.eval,h,bufferSize,Buffer.ofList,Buffer.spare,Runs.eval]

def observeResult {β : Type} (j : Account β) (r : β × Usage) : Observation := (j.view r.1,r.2)

/-- The attempted payload, prior to any host decision, gives the complete
observation and price of the original staged call. A missing offer is
equivalent to a denied procedure grant. -/
theorem Witness.offer {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op (Buffer × α) β} (w : Witness (pair bufferSize i) j code)
    {keys : List String} {limit : Nat} {script : Script}
    (generated : planScript w.plan keys limit = some script) (unique : Distinct keys)
    (xs : List Scalar.Word) (limit_ok : xs.length ≤ limit) (fits : xs.length < 2^32)
    (args : List Scalar.Word) (arity : keys.length = args.length)
    (a : α) (packed : i.view a = wordView args) (fuel space depth : Scalar.Word) :
    Reports xs ((script.entry (params keys) limit).offer [xs] (fuel::space::depth::args))
      ((invoke code xs a ⟨fuel.toNat,space.toNat,depth.toNat⟩).map (observeResult j)) := by
  let v := register keys xs fuel space depth args
  obtain ⟨money,read,data⟩ := loaded xs fuel space depth unique arity
  have len : (size limit).eval v = xs.length := by
    change ((Quantity.read (.var "len(input)")).cap limit).eval _ = _
    rw [Quantity.eval_cap,Quantity.eval_read]
    change min (register keys xs fuel space depth args "len(input)").toNat limit = _
    rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.min_eq_left limit_ok]
  obtain ⟨r,step,obs⟩ := Plan.compile_ok len w.plan (initial keys) generated
  have model : (initial keys).eval xs v = (pair bufferSize i).view (.ofList xs,a) := by
    change _ = Fact.Tree.pair (bufferSize.view (.ofList xs)) (i.view a)
    rw [packed]
    exact data
  rw [model,w.sound] at step
  dsimp only [v] at step obs
  rw [money] at step obs
  let b : Budget := ⟨fuel.toNat,space.toNat,depth.toNat⟩
  cases hr : code.run sem (.ofList xs,a) (b.cells - (xs.length+1)) with
  | mk out work =>
    change some (j.view (code.run sem (.ofList xs,a) (b.cells - (xs.length+1))).1,
      (code.run sem (.ofList xs,a) (b.cells - (xs.length+1))).2) = some r at step
    rw [hr] at step
    cases step
    rw [Script.offer,invoke_of_run _ _ _ _ hr]
    change Reports xs (script.eval (register keys xs fuel space depth args))
      ((if ((stage xs.length).seq work).Fits b then some (out,(stage xs.length).seq work)
        else none).map (observeResult j))
    change Reports xs _ (if ((stage xs.length).seq work).Fits b then
      some (j.view out,(stage xs.length).seq work) else none) at obs
    split <;> rename_i h <;> simpa [h,observeResult] using obs

end Lorenz.Owner
