import Lorenz.Loan.Schedule

/-!
# Comparing straight-line queries up to renaming

Pair the names written by corresponding instructions. A variable use
must refer to the same pair on both sides. Entering a call starts a fresh
scope, while its actual arguments are compared in the caller's scope.
-/
namespace Lorenz.Loan.Alpha
open Scalar

abbrev Names := List (String × String)

inductive Ref : Names → String → String → Prop where
  | free : Ref [] x x
  | here : Ref ((x,y)::ns) x y
  | tail : x ≠ a → y ≠ b → Ref ns x y → Ref ((a,b)::ns) x y

/-- Related names alias on one side exactly when they alias on the other.
This holds even when the proposed list repeats or shadows a binding. -/
theorem Ref.alias {ns : Names} {x y a b : String} (h : Ref ns x y) (k : Ref ns a b) :
    x = a ↔ y = b := by
  induction h generalizing a b with
  | free => cases k; rfl
  | here =>
    cases k with
    | here => exact iff_of_true rfl rfl
    | tail l r _ => exact iff_of_false (Ne.symm l) (Ne.symm r)
  | tail l r _ ih =>
    cases k with
    | here => exact iff_of_false l r
    | tail _ _ k => exact ih k

def Matches (ns : Names) (l r : Env) := ∀ x y, Ref ns x y → l x = r y

private theorem empty (l : Env) : Matches [] l l := by
  intro _ _ h
  cases h
  rfl

private theorem bind {ns : Names} {l r : Env} (h : Matches ns l r)
    (x y : String) {u v : Word} (eq : u = v) :
    Matches ((x,y)::ns) (put l x u) (put r y v) := by
  intro a b ref
  cases ref with
  | here => simp [put,eq]
  | tail ha hb prev => simp [put,ha,hb,h _ _ prev]

/-- Charge the search through old bindings as well as the AST walk. -/
def lookup (x y : String) : (ns : Names) → Check (PLift (Ref ns x y))
  | [] => if h : x = y then return ⟨by rw [h]; exact .free⟩ else failure
  | (a,b)::ns => do
    visit
    if h : x = a ∧ y = b then return ⟨by rw [h.1,h.2]; exact .here⟩
    if other : x ≠ a ∧ y ≠ b then
      let ⟨ref⟩ ← lookup x y ns
      return ⟨.tail other.1 other.2 ref⟩
    else failure

private def terms (ns : Names) : (a b : Term String) →
    Check (PLift (∀ l r, Matches ns l r → a.eval l = b.eval r))
  | .lit x, .lit y => do
    visit
    if eq : x = y then return ⟨fun _ _ _ => eq⟩ else failure
  | .var x, .var y => do
    visit
    let ⟨ref⟩ ← lookup x y ns
    return ⟨fun _ _ h => h _ _ ref⟩
  | .unary op a, .unary op' b => do
    visit
    if eq : op = op' then
      let ⟨law⟩ ← terms ns a b
      return ⟨by intro l r h; rw [Term.eval,Term.eval,eq,law l r h]⟩
    else failure
  | .bin op a x, .bin op' b y => do
    visit
    if eq : op = op' then
      let ⟨first⟩ ← terms ns a b
      let ⟨second⟩ ← terms ns x y
      return ⟨by intro l r h; rw [Term.eval,Term.eval,eq,first l r h,second l r h]⟩
    else failure
  | .select c a x, .select d b y => do
    visit
    let ⟨test⟩ ← terms ns c d
    let ⟨first⟩ ← terms ns a b
    let ⟨second⟩ ← terms ns x y
    return ⟨by intro l r h; rw [Term.eval,Term.eval,test l r h,first l r h,second l r h]⟩
  | _, _ => failure

private def expr (ns : Names) (a b : Expr) :
    Check (PLift (∀ l r, Matches ns l r → a.eval l = b.eval r)) := do
  let ⟨x,hx⟩ ← a.symbol .linked
  let ⟨y,hy⟩ ← b.symbol .linked
  let ⟨law⟩ ← terms ns x y
  return ⟨by intro l r h; rw [hx,hy,law l r h]⟩

private abbrev Vars := Std.HashMap String Word
private def values (m : Vars) : Env := fun x => m.getD x 0

private theorem insert (m : Vars) (x : String) (v : Word) :
    values (m.insert x v) = put (values m) x v := by
  funext y
  by_cases h : y = x
  · subst y; simp [values,put]
  · simp [values,put,Std.HashMap.getD_insert,h,Ne.symm h]

private def fill (m : Vars) (params : List String) (args : Args) (env : Env) : Vars :=
  (params.zip (args.run env).1).foldl (fun vs p => vs.insert p.1 p.2) m

private def arguments (caller ns : Names) : (ps qs : List String) → (as bs : Args) →
    Check {out : Names // ∀ l r, Matches caller l r → ∀ u v, Matches ns (values u) (values v) →
      Matches out (values (fill u ps as l)) (values (fill v qs bs r))}
  | [], [], .nil, .nil => return ⟨ns,fun _ _ _ _ _ h => h⟩
  | p::ps, q::qs, .cons a as, .cons b bs => do
    let ⟨arg⟩ ← expr caller a b
    let ⟨out,rest⟩ ← arguments caller ((p,q)::ns) ps qs as bs
    return ⟨out, by
      intro l r h u v prev
      have next := bind prev p q (arg _ _ h)
      rw [← insert,← insert] at next
      exact rest l r h _ _ next⟩
  | _, _, _, _ => failure

private def enter (caller : Names) (x y : String) (ps qs : List String) (as bs : Args) :
    Check {out : Names // ∀ l r, Matches caller l r → ∀ n,
      Matches out (values (Scope.start x n [] ps (as.run l).1).locals)
        (values (Scope.start y n [] qs (bs.run r).1).locals)} := do
  let ⟨out,init⟩ ← arguments caller [] ps qs as bs
  let left := "len(" ++ x ++ ")"
  let right := "len(" ++ y ++ ")"
  return ⟨(left,right)::out,by
    intro l r h n
    have same := bind (init l r h {} {} (empty _)) left right
      (rfl : BitVec.ofNat 32 n = _)
    rw [← insert,← insert] at same
    exact same⟩

private structure Agrees {n} (ns : Names) (s t : State n) : Prop where
  width : s.span = t.span
  data : s.data = t.data
  flow : s.flow = t.flow
  locals : s.flow = .active → Matches ns s.env t.env

variable {ns mid out : Names} {n : Nat} {s t : State n}

private theorem Agrees.write (h : Agrees ns s t) (x y : String) {u v : Word} (eq : u = v) :
    Agrees ((x,y)::ns) (s.put x u) (t.put y v) := by
  refine ⟨h.width,h.data,h.flow,fun live => ?_⟩
  change Matches _ (values (s.locals.insert x u)) (values (t.locals.insert y v))
  rw [insert,insert]
  exact bind (h.locals live) x y eq

private def ran (b : Block) (s : State n) (k : Nat) := ((b.compile n n).run sem s k).1

private def Sim (ns out : Names) (a b : Block) : Prop :=
  ∀ {n} (s t : State n) k j, s.flow = .active → Agrees ns s t →
    Agrees out (ran a s k) (ran b t j)

private theorem ran_seq (a b : Block) (s : State n) (k : Nat) :
    ∃ m, ran (.seq a b) s k =
      if (ran a s k).flow = .active then ran b (ran a s k) m else ran a s k := by
  refine ⟨((a.compile n n).run sem s k).2.cells.remaining k,?_⟩
  simp only [ran,Block.compile,Block.compileFor,Prog.run,Prog.thenRun,sem,beq_iff_eq]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false,Sum.elim_inl,Sum.elim_inr] <;> rfl

private theorem sequence {a b x y : Block} (left : Sim ns mid a b) (right : Sim mid out x y) :
    Sim ns out (.seq a x) (.seq b y) := by
  intro n s t k j live h
  have step := left s t k j live h
  obtain ⟨m,l⟩ := ran_seq a x s k
  obtain ⟨p,r⟩ := ran_seq b y t j
  rw [l,r,← step.flow]
  split
  · exact right _ _ _ _ ‹_› step
  · exact ⟨step.width,step.data,step.flow,by intro; contradiction⟩

private theorem partition {x y a b : String} {e f : Expr}
    (law : ∀ l r, Matches ((x,y)::ns) l r → e.eval l = f.eval r) :
    Sim ns ((a,b)::ns) (.partition ⟨.target,x,e,a⟩) (.partition ⟨.target,y,f,b⟩) := by
  intro n s t k j live h
  have same : s.accepts ⟨.target,x,e,a⟩ = t.accepts ⟨.target,y,f,b⟩ := by
    funext i
    have read : s.read .target i = t.read .target i := by simp [State.read,h.data,h.width]
    simp only [State.accepts,law _ _ (bind (h.locals live) x y read)]
  simp only [ran,Block.partition_run,State.report,State.size,h.width,same]
  exact h.write a b rfl

private theorem nested {x y a b : String} {ps qs : List String} {as bs : Args}
    {p q : Bound} {u v : Block}
    (setup : ∀ l r, Matches ns l r → ∀ n,
      Matches mid (values (Scope.start x n [] ps (as.run l).1).locals)
        (values (Scope.start y n [] qs (bs.run r).1).locals))
    (inner : Sim mid out u v) :
    Sim ns ((a,b)::ns)
      (.inlineCall ⟨x,[],ps,as,none,some a,p⟩ u)
      (.inlineCall ⟨y,[],qs,bs,none,some b,q⟩ v) := by
  intro n s t k j live h
  let c : Call := ⟨x,[],ps,as,none,some a,p⟩
  let d : Call := ⟨y,[],qs,bs,none,some b,q⟩
  have init : Agrees mid (s.enter c).1 (t.enter d).1 := by
    refine ⟨?_,h.data,rfl,fun _ => ?_⟩
    · simp [State.enter,c,d,Scope.start,h.width]
    · have vars := setup _ _ (h.locals live) t.span
      simp only [State.enter,c,d,Option.map_none,Option.getD_none,Nat.min_self,
        List.map_nil,h.width]
      exact vars
  let l := ran u (s.enter c).1 ((Usage.tick (as.cost + 1)).cells.remaining k)
  let r := ran v (t.enter d).1 ((Usage.tick (bs.cost + 1)).cells.remaining j)
  have done : Agrees out l r := inner _ _ _ _ rfl init
  have result : l.result = r.result := by rw [State.result,State.result,done.flow]
  have restore : Agrees ns (⟨s.toScope,l.data⟩ : State n) ⟨t.toScope,r.data⟩ :=
    ⟨h.width,done.data,h.flow,h.locals⟩
  exact restore.write a b result

private def blocks (ns : Names) : (x y : Block) → Check {out : Names // Sim ns out x y}
  | .skip, .skip => do
    visit
    return ⟨ns,fun _ _ _ _ _ h => h⟩
  | .act (.assign x a), .act (.assign y b) => do
    visit
    let ⟨law⟩ ← expr ns a b
    return ⟨(x,y)::ns,fun _ _ _ _ live h => h.write x y (law _ _ (h.locals live))⟩
  | .act (.ret (some a)), .act (.ret (some b)) => do
    visit
    let ⟨law⟩ ← expr ns a b
    return ⟨ns,by
      intro _ s t _ _ live h
      exact ⟨h.width,h.data,congrArg Flow.done (law _ _ (h.locals live)),by intro; contradiction⟩⟩
  | .partition ⟨.target,x,a,dst⟩, .partition ⟨.target,y,b,other⟩ => do
    visit
    let ⟨law⟩ ← expr ((x,y)::ns) a b
    return ⟨_,partition law⟩
  | .seq a x, .seq b y => do
    visit
    let ⟨mid,left⟩ ← blocks ns a b
    let ⟨out,right⟩ ← blocks mid x y
    return ⟨out,sequence left right⟩
  | .inlineCall ⟨x,[],ps,as,none,some a,_⟩ u,
    .inlineCall ⟨y,[],qs,bs,none,some b,_⟩ v => do
    visit
    let ⟨mid,setup⟩ ← enter ns x y ps qs as bs
    let ⟨_,inner⟩ ← blocks mid u v
    return ⟨_,nested setup inner⟩
  | _, _ => failure

/-- Compare arguments under the caller's pairing, then use fresh local
scopes for the callees. Equality includes unsorted inputs and arbitrarily
long arrays. The caller checks prices and privileges independently. -/
def sameUnder (caller : Names) (f g : Func) (as bs : Args) :
    Check (PLift (∀ (xs : List Word) (u v : Env), Matches caller u v →
      (f.run xs [] (as.run u).1).2 = (g.run xs [] (bs.run v).1).2)) := do
  let ⟨ns,setup⟩ ← enter caller f.target g.target f.params g.params as bs
  let ⟨_,exec⟩ ← blocks ns f.body g.body
  return ⟨by
    intro xs u v h
    let l := f.initial xs [] (as.run u).1
    let r := g.initial xs [] (bs.run v).1
    have init : Agrees ns l r := by
      simp only [l,r,Func.initial,List.map_nil,List.zip_nil_right]
      exact ⟨rfl,rfl,rfl,fun _ => setup _ _ h _⟩
    have eq := (exec l r 0 0 rfl init).flow
    simp only [Func.run,(f.execute_refines xs [] _).1,(g.execute_refines xs [] _).1]
    exact congrArg (fun flow => match flow with | Flow.done x => x | _ => 0) eq⟩

def same (f g : Func) (as bs : Args) :
    Check (PLift (∀ (xs : List Word) (env : Env),
      (f.run xs [] (as.run env).1).2 = (g.run xs [] (bs.run env).1).2)) := do
  let ⟨law⟩ ← sameUnder [] f g as bs
  return ⟨fun xs env => law xs env env (empty env)⟩

end Lorenz.Loan.Alpha
