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

theorem Witness.staged_result {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code) (a : α) (n : Nat) (b : Budget)
    (r : Observation) (h : w.plan.eval (i.view a) (b.cells - (n+1)) = some r) :
    result b (stage n) r = (staged code n a b).map (observeResult j) := by
  rw [w.sound] at h
  cases hr : code.run sem a (b.cells - (n+1)) with
  | mk out work =>
    change some (j.view (code.run sem a (b.cells - (n+1))).1,
      (code.run sem a (b.cells - (n+1))).2) = some r at h
    rw [hr] at h
    cases h
    rw [staged_of_run _ _ _ _ hr]
    simp only [result]
    split <;> rfl

theorem read_size (v : Env) {limit n : Nat} (bound : n ≤ limit) (fits : n < 2^32)
    (read : v "len(input)" = BitVec.ofNat 32 n) : (size limit).eval v = n := by
  change ((Quantity.read (.var "len(input)")).cap limit).eval _ = _
  rw [Quantity.eval_cap,Quantity.eval_read]
  change min (v "len(input)").toNat limit = _
  rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.min_eq_left bound]

/-- The attempted payload, prior to any host decision, gives the complete
observation and price of the original staged call. A missing offer is
equivalent to a denied procedure grant. -/
theorem Witness.offer_staged {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code)
    {keys : List String} {limit : Nat} {script : Script}
    (generated : planScript w.plan keys limit = some script) (unique : Distinct keys)
    (xs : List Scalar.Word) (limit_ok : xs.length ≤ limit) (fits : xs.length < 2^32)
    (args : List Scalar.Word) (arity : keys.length = args.length)
    (a : α) (packed : i.view a = .pair (bufferSize.view (.ofList xs)) (wordView args))
    (fuel space depth : Scalar.Word) :
    Reports xs ((script.entry (params keys) limit).offer [xs] (fuel::space::depth::args))
      ((staged code xs.length a ⟨fuel.toNat,space.toNat,depth.toNat⟩).map (observeResult j)) := by
  let v := register keys xs fuel space depth args
  obtain ⟨money,read,data⟩ := loaded xs fuel space depth unique arity
  have len := read_size v limit_ok fits read
  obtain ⟨r,step,obs⟩ := Plan.compile_ok len w.plan (initial keys) generated
  have model : (initial keys).eval xs v = i.view a := data.trans packed.symm
  rw [model] at step
  dsimp only [v] at step obs
  rw [money] at step obs
  rw [Script.offer,← w.staged_result a xs.length _ r step]
  exact obs

end Lorenz.Owner
