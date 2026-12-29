import Lorenz.Wasm.Machine

/-!
A module has one function. The parameters occupy its first locals. A
`local.set` can initialize the next unused i32 local or replace an
initialized one, including a parameter. There are no imports, calls, loops,
memory writes or implicit allocations. An optional data segment occupies
a fixed number of linear memory pages.
-/
namespace Lorenz.Wasm

def store (env : Env) (slot : Nat) (value : Word) : Env :=
  fun i => if i = slot then value else env i

inductive Body where
  | ret (value : Expr)
  | save (value : Expr) (next : Body)
  | update (index : Nat) (value : Expr) (next : Body)
  deriving DecidableEq, Repr

def Body.locals : Body → Nat
  | .ret _ => 0
  | .save _ rest => rest.locals + 1
  | .update _ _ rest => rest.locals

def Body.eval (env : Env) (slot : Nat) : Body → Option Word
  | .ret e => e.eval env
  | .save e rest => do rest.eval (store env slot (← e.eval env)) (slot+1)
  | .update i e rest => do rest.eval (store env i (← e.eval env)) slot

def Cost.save (e k : Cost) : Cost :=
  ⟨e.ops + 1 + k.ops,max e.stack k.stack,max e.control k.control⟩

theorem Cost.Le.save {x x' k k' : Cost} (h : x.Le x') (g : k.Le k') :
    (x.save k).Le (x'.save k') := by simp only [Cost.Le,Cost.save] at *; omega

def Body.cost : Body → Cost
  | .ret e => e.cost.unary
  | .save e rest | .update _ e rest => e.cost.save rest.cost

def Body.spent (env : Env) (slot : Nat) : Body → Cost
  | .ret e => (e.spent env).unary
  | .save e rest => (e.spent env).save
    (rest.spent (store env slot ((e.eval env).getD 0)) (slot+1))
  | .update i e rest => (e.spent env).save
    (rest.spent (store env i ((e.eval env).getD 0)) slot)

theorem Body.spent_le (env : Env) (slot : Nat) (b : Body) : (b.spent env slot).Le b.cost := by
  induction b generalizing env slot with
  | ret e => exact (e.spent_le env).unary
  | save e _ ih | update _ e _ ih => exact (e.spent_le env).save (ih _ _)

/-- The final `return` and each store cost one instruction. No stack debris
may survive from one statement to the next. -/
def Body.run (cap d : Nat) : Body → Env → Nat → Nat → Option (Word × Nat)
  | .ret e, env, _, n => do
    let ([v],k+1) ← e.run env cap [] n d | none
    return (v,k)
  | .save e rest, env, slot, n => do
    let ([v],k+1) ← e.run env cap [] n d | none
    rest.run cap d (store env slot v) (slot+1) k
  | .update i e rest, env, slot, n => do
    let ([v],k+1) ← e.run env cap [] n d | none
    rest.run cap d (store env i v) slot k

theorem Body.funded_path {b : Body} {env : Env} {slot : Nat} {w : Word}
    (h : b.eval env slot = some w) (n cap d : Nat)
    (steps : (b.spent env slot).ops ≤ n) (space : (b.spent env slot).stack ≤ cap)
    (labels : (b.spent env slot).control ≤ d) :
    ∃ left, b.run cap d env slot n = some (w,left) ∧ n = left + (b.spent env slot).ops := by
  induction b generalizing env slot n with
  | ret e =>
    simp only [spent, Cost.unary] at steps space labels ⊢
    obtain ⟨_|k,eq,le⟩ := Expr.funded_path (e := e) h [] n cap d (by omega) (by simpa) labels
    · omega
    exact ⟨k,by simp [run,eq],by omega⟩
  | save e rest ih | update _ e rest ih =>
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,hk⟩ := h
    simp only [spent,Cost.save,hv,Option.getD_some] at steps space labels ⊢
    obtain ⟨_|k,eq,le⟩ := Expr.funded_path hv [] n cap d (by omega)
      (by simp only [List.length_nil,Nat.zero_add]; omega) (by omega)
    · omega
    obtain ⟨left,exec,spent⟩ := ih hk k (by omega) (by omega) (by omega)
    exact ⟨left,by simp [run,eq,exec],by omega⟩

theorem Body.funded {b : Body} {env : Env} {slot : Nat} {w : Word}
    (h : b.eval env slot = some w) (n cap d : Nat)
    (steps : b.cost.ops ≤ n) (space : b.cost.stack ≤ cap) (labels : b.cost.control ≤ d) :
    ∃ left, b.run cap d env slot n = some (w,left) ∧ n ≤ left + b.cost.ops := by
  obtain ⟨o,t,c⟩ := spent_le env slot b
  obtain ⟨left,exec,eq⟩ := funded_path h n cap d (by omega) (by omega) (by omega)
  exact ⟨_,exec,by omega⟩

structure Module where
  arity : Nat
  body : Body
  image : ByteArray := .empty
  deriving DecidableEq

def Module.pages (m : Module) := (m.image.size + 65535) / 65536

theorem Module.room (m : Module) : m.image.size ≤ m.pages * 65536 := by
  unfold pages
  omega

structure Bill extends Cost where
  locals : Nat
  pages : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def Module.price (m : Module) (size : Nat) (cost : Cost) : Bill :=
  ⟨cost,m.arity + m.body.locals,m.pages,size⟩

def Module.bill (m : Module) (size : Nat) : Bill := m.price size m.body.cost

def Bill.Fits (need limit : Bill) : Prop :=
  need.ops ≤ limit.ops ∧ need.stack ≤ limit.stack ∧ need.control ≤ limit.control ∧
  need.locals ≤ limit.locals ∧ need.pages ≤ limit.pages ∧ need.bytes ≤ limit.bytes

instance (x y : Bill) : Decidable (x.Fits y) := by unfold Bill.Fits; infer_instance

theorem Bill.refl (x : Bill) : x.Fits x := by simp [Fits]

def Module.execute (m : Module) (size : Nat) (env : Env) (limit : Bill) :
    Option (Word × Nat) :=
  if m.arity + m.body.locals ≤ limit.locals ∧ m.pages ≤ limit.pages ∧ size ≤ limit.bytes then
    m.body.run limit.stack limit.control env m.arity limit.ops
  else none

theorem Module.funded {m : Module} {size : Nat} {limit : Bill} {env : Env} {w : Word}
    (h : m.body.eval env m.arity = some w) (ok : (m.bill size).Fits limit) :
    ∃ left, m.execute size env limit = some (w,left) ∧ limit.ops ≤ left + m.body.cost.ops := by
  obtain ⟨steps,space,control,rest⟩ := ok
  simp only [bill,price] at rest
  rw [execute,ite_eq_left rest]
  exact Body.funded h _ _ _ steps space control

theorem Module.funded_path {m : Module} {size : Nat} {limit : Bill} {env : Env}
    {w : Word} {k : Cost} (h : m.body.eval env m.arity = some w)
    (bound : (m.body.spent env m.arity).Le k) (ok : (m.price size k).Fits limit) :
    ∃ left, m.execute size env limit = some (w,left) ∧
      limit.ops = left + (m.body.spent env m.arity).ops := by
  obtain ⟨steps,space,control,rest⟩ := ok
  simp only [price] at rest
  rw [execute,ite_eq_left rest]
  exact Body.funded_path h _ _ _ (Nat.le_trans bound.1 steps)
    (Nat.le_trans bound.2.1 space) (Nat.le_trans bound.2.2 control)

end Lorenz.Wasm
