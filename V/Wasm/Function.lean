import V.Wasm.Machine

/-!
A module has one function. Its parameters occupy the first locals and each
`local.set` initializes the next unused i32 local. This lets the compiler
share expensive pure computations. There are no imports, calls, loops,
memory writes or implicit allocations. An optional data segment occupies
a fixed number of linear memory pages.
-/
namespace V.Wasm

def store (env : Env) (slot : Nat) (value : Word) : Env :=
  fun i => if i = slot then value else env i

inductive Body where
  | ret (value : Expr)
  | save (value : Expr) (next : Body)
  deriving DecidableEq, Repr

def Body.locals : Body → Nat
  | .ret _ => 0
  | .save _ rest => rest.locals + 1

def Body.eval (env : Env) (slot : Nat) : Body → Option Word
  | .ret e => e.eval env
  | .save e rest => do rest.eval (store env slot (← e.eval env)) (slot+1)

def Cost.save (e k : Cost) : Cost :=
  ⟨e.ops + 1 + k.ops,max e.stack k.stack,max e.control k.control⟩

def Body.cost : Body → Cost
  | .ret e => e.cost.unary
  | .save e rest => e.cost.save rest.cost

/-- The final `return` and each store cost one instruction. No stack debris
may survive from one statement to the next. -/
def Body.run (cap d : Nat) : Body → Env → Nat → Nat → Option (Word × Nat)
  | .ret e, env, _, n => do
    let ([v],k+1) ← e.run env cap [] n d | none
    return (v,k)
  | .save e rest, env, slot, n => do
    let ([v],k+1) ← e.run env cap [] n d | none
    rest.run cap d (store env slot v) (slot+1) k

theorem Body.funded {b : Body} {env : Env} {slot : Nat} {w : Word}
    (h : b.eval env slot = some w) (n cap d : Nat)
    (steps : b.cost.ops ≤ n) (space : b.cost.stack ≤ cap) (labels : b.cost.control ≤ d) :
    ∃ left, b.run cap d env slot n = some (w,left) ∧ n ≤ left + b.cost.ops := by
  induction b generalizing env slot n with
  | ret e =>
    simp only [cost, Cost.unary] at steps space labels ⊢
    obtain ⟨_|k,eq,le⟩ := Expr.funded (e := e) h [] n cap d (by omega) (by simpa) labels
    · omega
    exact ⟨k,by simp [run,eq],by omega⟩
  | save e rest ih =>
    simp only [cost, Cost.save] at steps space labels ⊢
    simp only [eval,bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,hk⟩ := h
    obtain ⟨_|k,eq,le⟩ := Expr.funded hv [] n cap d (by omega)
      (by simp only [List.length_nil,Nat.zero_add]; omega) (by omega)
    · omega
    obtain ⟨left,exec,spent⟩ := ih hk k (by omega) (by omega) (by omega)
    exact ⟨left,by simp [run,eq,exec],by omega⟩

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

def Module.bill (m : Module) (size : Nat) : Bill :=
  ⟨m.body.cost,m.arity + m.body.locals,m.pages,size⟩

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
  simp only [bill] at rest
  rw [execute,ite_eq_left rest]
  exact Body.funded h _ _ _ steps space control

end V.Wasm
