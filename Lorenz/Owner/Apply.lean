import Lorenz.Owner.Emit
import Lorenz.Owner.Finish

/-!
# Compile a witnessed procedure on one owned array

The caller supplies an array, three grants and the procedure's
word arguments. A returned owner also supplies its spare capacity.
The compiler specializes to the interface and input bounds. The payload and the grants remain runtime values.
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

/-- Only the resume interface contains the private spare parameter.
It appears after the grants, before the procedure's public words. -/
def Origin.prepend {α : Type} (o : Origin) (x : α) (xs : List α) : List α :=
  match o with
  | .fresh => xs
  | .resume _ => x :: xs

def Origin.keys (o : Origin) := o.prepend "$spare"
def Origin.words (o : Origin) (spare : Scalar.Word) := o.prepend spare

theorem Origin.arity (o : Origin) (spare : Scalar.Word) {ks : List String} {args : List Scalar.Word}
    (arity : ks.length = args.length) : (o.keys ks).length = (o.words spare args).length := by
  cases o <;> simp [keys,words,prepend,arity]

def Origin.spare : Origin → Quantity
  | .fresh => .lit 0
  | .resume bound => (Quantity.read (.var "$spare")).cap bound

def Origin.charge (o : Origin) (n : Quantity) : Charges :=
  let fee := match o with
    | .fresh => Gate.mk (n.add (.lit 3)) (.lit 0)
    | .resume _ => .zero
  ⟨fee,⟨(n.add o.spare).add (.lit 1),.lit 0⟩,.zero⟩

theorem Origin.charge_eval (o : Origin) {v : Env} {n : Quantity} {k r : Nat}
    (len : n.eval v = k) (room : o.spare.eval v = r) :
    (o.charge n).eval v = o.prior k r := by
  cases o with
  | fresh => simp [charge,prior,len,stage,Origin.spare]
  | resume _ => simp [charge,prior,len,room,hold]

def owned (xs : List Scalar.Word) (spare : Nat) : Buffer :=
  ⟨xs,xs.length + spare,Nat.le_add_right _ _⟩

theorem owned_spare (xs : List Scalar.Word) (r : Nat) : (owned xs r).spare = r := by
  simp [owned,Buffer.spare]

def initial (keys : List String) (o : Origin) : Symbol :=
  .pair (.pair (.atom o.spare) (.words [])) (initialWords keys)

def size (limit : Nat) : Quantity := (Quantity.read (.var "len(input)")).cap limit

def planScript (p : Plan) (keys : List String) (limit : Nat) (o : Origin) :=
  p.compile (size limit) (initial keys o) (o.charge (size limit))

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
    (fuel space depth spare : Scalar.Word) {o : Origin}
    (room : spare.toNat ≤ o.bound) (unique : Distinct (o.keys keys))
    (arity : keys.length = args.length) :
    let v := register (o.keys keys) xs fuel space depth (o.words spare args)
    grant v = ⟨fuel.toNat,space.toNat,depth.toNat⟩ ∧
    v "len(input)" = BitVec.ofNat 32 xs.length ∧
    o.spare.eval v = spare.toNat ∧
    (initial keys o).eval xs v =
      Fact.Tree.pair (bufferSize.view (owned xs spare.toNat)) (wordView args) := by
  let ps := (params (o.keys keys)).zip (fuel::space::depth::o.words spare args) ++
    [("len(input)",BitVec.ofNat 32 xs.length)]
  have nd : (ps.map Prod.fst).Nodup := by
    have count : (params (o.keys keys)).length ≤ (fuel::space::depth::o.words spare args).length := by
      simp [params,o.arity spare arity]
    simpa [ps,List.map_fst_zip count,Distinct] using unique
  let v := register (o.keys keys) xs fuel space depth (o.words spare args)
  have get : ∀ k w, (k,w) ∈ ps → v k = w := lookup_word ps nd
  have h := words_loaded keys args xs v arity (fun k w m => get _ _ (by
    cases o <;> simp [ps,params,Origin.keys,Origin.words,Origin.prepend,m]))
  have seen : o.spare.eval v = spare.toNat := by
    cases o with
    | fresh => exact (Nat.eq_zero_of_le_zero room).symm
    | resume n =>
      have eq : v "$spare" = spare := get _ _ (by
        simp [ps,params,Origin.keys,Origin.words,Origin.prepend])
      rw [Origin.spare,Quantity.eval_cap,Quantity.eval_read]
      exact (congrArg (fun w : Scalar.Word => min w.toNat n) eq).trans (Nat.min_eq_left room)
  refine ⟨?_,get _ _ (by simp [ps]),seen,?_⟩
  · change grant v = _
    simp [grant, get "$fuel" fuel (by simp [ps,params]), get "$space" space (by simp [ps,params]),
      get "$depth" depth (by simp [ps,params])]
  · change (initial keys o).eval xs v = _
    simp [initial,Symbol.eval,h,bufferSize,owned_spare,Runs.eval,seen]
    rfl

def observeResult {β : Type} (j : Account β) (r : β × Usage) : Observation := (j.view r.1,r.2)

theorem Witness.funded_result {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code) (a : α) (u : Usage) (good : u.Valid) (b : Budget)
    (r : Observation) (h : w.plan.eval (i.view a) (u.remaining b).cells = some r) :
    result b u r = (funded code u a b).map (observeResult j) := by
  rw [w.sound] at h
  cases hr : code.run sem a (u.remaining b).cells with
  | mk out work =>
    change some (j.view (code.run sem a (u.remaining b).cells).1,
      (code.run sem a (u.remaining b).cells).2) = some r at h
    rw [hr] at h
    cases h
    rw [funded_of_run _ _ _ _ good hr]
    simp only [result]
    split <;> rfl

theorem read_size (v : Env) {limit n : Nat} (bound : n ≤ limit) (fits : n < 2^32)
    (read : v "len(input)" = BitVec.ofNat 32 n) : (size limit).eval v = n := by
  change ((Quantity.read (.var "len(input)")).cap limit).eval _ = _
  rw [Quantity.eval_cap,Quantity.eval_read]
  change min (v "len(input)").toNat limit = _
  rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.min_eq_left bound]

/-- The attempted payload, prior to any host decision, gives the complete
observation and price of the original typed call. A missing offer is
equivalent to a denied procedure grant. -/
theorem Witness.offer_funded {α β : Type} {i : Account α} {j : Account β}
    {code : Prog Op α β} (w : Witness i j code)
    {keys : List String} {limit : Nat} {script : Script} {o : Origin}
    (generated : planScript w.plan keys limit o = some script) (unique : Distinct (o.keys keys))
    (xs : List Scalar.Word) (limit_ok : xs.length ≤ limit) (fits : xs.length < 2^32)
    (args : List Scalar.Word) (arity : keys.length = args.length)
    (spare : Scalar.Word) (room : spare.toNat ≤ o.bound)
    (a : α) (packed : i.view a = .pair (bufferSize.view (owned xs spare.toNat)) (wordView args))
    (fuel space depth : Scalar.Word) :
    Reports xs ((script.entry (params (o.keys keys)) limit).offer [xs]
      (fuel::space::depth::o.words spare args))
      ((funded code (o.prior xs.length spare.toNat) a ⟨fuel.toNat,space.toNat,depth.toNat⟩).map (observeResult j)) := by
  let v := register (o.keys keys) xs fuel space depth (o.words spare args)
  obtain ⟨money,read,seen,data⟩ := loaded xs fuel space depth spare room unique arity
  have len := read_size v limit_ok fits read
  obtain ⟨r,step,obs⟩ := Plan.compile_ok len w.plan (initial keys o) _ generated
  have model : (initial keys o).eval xs v = i.view a := data.trans packed.symm
  rw [model] at step
  rw [o.charge_eval len seen] at step obs
  dsimp only [v] at step obs
  rw [money] at step obs
  rw [Script.offer,← w.funded_result a _ (o.valid _ _) _ r step]
  exact obs

end Lorenz.Owner
