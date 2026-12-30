import Lorenz.Plugin.Seek
import Lorenz.Plugin.Scalar
import Lorenz.Loan.Schedule

/-!
# Straight-line queries over an immutable reader

Compile the resolved loan body, including its nested calls. Every binding
has a fresh slot. A call evaluates arguments in the caller's environment
and starts the callee with only its parameters and the length of the reader.
Returning keeps the result slot and restores the caller's other bindings.
-/
namespace Lorenz.Plugin.Query
open Scalar (Word Env Args)

private abbrev Slots := String → Option Nat

private def bindSlot (slot : Slots) (key : String) (i : Nat) : Slots :=
  fun x => if x = key then some i else slot x

private def Matches (slot : Slots) (limit : Nat) (s : State) (env : Env) : Prop :=
  ∀ x i, slot x = some i → i < limit ∧ s.env i = env x

private structure Run (rs : Stream.Readers) (p : Code) (base limit : Nat) (s t : State) : Prop where
  eval : p.eval rs s = some t
  sink : t.sink = s.sink
  live : t.stopped = false
  le : base ≤ limit
  keep : ∀ j, j < base → t.env j = s.env j

variable {rs : Stream.Readers} {p q : Code} {base mid limit : Nat} {s t u : State}
  {slot : Slots} {env : Env}

private theorem Run.seq (a : Run rs p base mid s t) (b : Run rs q mid limit t u) :
    Run rs (.seq p q) base limit s u :=
  ⟨by simp [Code.eval, a.eval, a.live, b.eval], b.sink.trans a.sink, b.live,
    Nat.le_trans a.le b.le, fun j h => (b.keep j (Nat.lt_of_lt_of_le h a.le)).trans (a.keep j h)⟩

private theorem Run.set {e : Wasm.Expr} {v : Word} (live : s.stopped = false)
    (h : e.eval s.env = some v) :
    Run rs (.set base e) base (base+1) s (s.write base v) :=
  ⟨by simp [Code.eval,h], rfl, live, Nat.le_succ _, by
    intro i hi
    simp [Wasm.store,Nat.ne_of_lt hi]⟩

private theorem Matches.keep (m : Matches slot base s env) (run : Run rs p base limit s t) :
    Matches slot limit t env := by
  intro x i h
  obtain ⟨lt,val⟩ := m x i h
  exact ⟨Nat.lt_of_lt_of_le lt run.le, (run.keep i lt).trans val⟩

private theorem Matches.bind (m : Matches slot limit s env) (key : String) {i : Nat}
    {v : Word} (lt : i < limit) (val : s.env i = v) :
    Matches (bindSlot slot key i) limit s (Scalar.put env key v) := by
  intro x j h
  by_cases same : x = key
  · subst x
    simp [bindSlot] at h
    subst j
    exact ⟨lt,by simp [Scalar.put,val]⟩
  · simp only [bindSlot, Scalar.put, same, ite_false] at h ⊢
    exact m x j h

private abbrev Vars := Std.HashMap String Word

private def values (m : Vars) : Env := fun x => m.getD x 0

private theorem insert (m : Vars) (x : String) (v : Word) :
    values (m.insert x v) = Scalar.put (values m) x v := by
  funext y
  by_cases h : y = x
  · subst y; simp [values,Scalar.put]
  · simp [values,Scalar.put,Std.HashMap.getD_insert,h,Ne.symm h]

private def term (slot : Slots) (e : Scalar.Expr) :
    Except String {t : Wasm.Expr // ∀ (s : State) (env : Env) (n : Nat),
      Matches slot n s env → t.eval s.env = some (e.eval env)} :=
  match h : lowerExpr slot e with
  | .error msg => .error msg
  | .ok t => .ok ⟨t,fun _ _ _ m => lowerExpr_sound h _ _ fun x i a => (m x i a).2⟩

private structure Image where
  code : Code
  slot : Slots
  limit : Nat
  result : Option Nat := none

private def Prepared (caller dest : Slots) (base : Nat) (params : List String) (args : Args)
    (out : Image) : Prop :=
  ∀ (rs : Stream.Readers) (s : State) (env : Env) (vars : Vars), s.stopped = false →
    Matches caller base s env → Matches dest base s (values vars) →
    ∃ t, Run rs out.code base out.limit s t ∧
      Matches out.slot out.limit t (values ((params.zip (args.run env).1).foldl
        (fun (m : Vars) p => m.insert p.1 p.2) vars))

/-- Preserve all caller bindings until every actual argument has been
evaluated, even when parameter names shadow them. -/
private def arguments (caller dest : Slots) (base : Nat) :
    (params : List String) → (args : Args) →
    Except String {out : Image // Prepared caller dest base params args out}
  | [], .nil => return ⟨⟨.skip,dest,base,none⟩, by
      intro rs s env vars live _ m
      exact ⟨s, ⟨rfl,rfl,live,Nat.le_refl _,fun _ _ => rfl⟩,m⟩⟩
  | name::params, .cons e args => do
    let ⟨a,ok⟩ ← term caller e
    let ⟨out,rest⟩ ← arguments caller (bindSlot dest name base) (base+1) params args
    return ⟨{out with code := .seq (.set base a) out.code}, by
      intro rs s env vars live m n
      have run : Run rs _ base _ s _ := Run.set live (ok s env base m)
      have bound := (n.keep run).bind name (Nat.lt_succ_self base)
        (v := e.eval env) (by simp [Wasm.store])
      rw [← insert] at bound
      obtain ⟨t,rt,mt⟩ := rest rs _ env _ run.live (m.keep run) bound
      exact ⟨t,run.seq rt,mt⟩⟩
  | _, _ => throw "wrong number of word arguments in plugin query"

private def data (xs : List Word) : Vector Word xs.length := ⟨xs.toArray,List.size_toArray⟩

private abbrev Source (rs : Stream.Readers) (reader : Nat) :=
  Loan.State (Stream.readAt rs reader).length

private def start (xs : List Word) (target : String) (params : List String) (args : List Word) :
    Loan.State xs.length :=
  ⟨Loan.Scope.start target xs.length [] params args, data xs⟩

private structure Agrees (rs : Stream.Readers) (reader : Nat) (slot : Slots) (base : Nat)
    (s : State) (l : Source rs reader) : Prop where
  mapped : Matches slot base s l.env
  lt : lenSlot reader < base
  length : (s.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length
  span : l.span = (Stream.readAt rs reader).length
  data_eq : l.data = data (Stream.readAt rs reader)

variable {reader capacity : Nat} {l : Source rs reader}

private theorem Agrees.keep (a : Agrees rs reader slot base s l) (run : Run rs p base limit s t) :
    Agrees rs reader slot limit t l :=
  ⟨a.mapped.keep run,Nat.lt_of_lt_of_le a.lt run.le,
    by rw [run.keep _ a.lt, a.length],a.span,a.data_eq⟩

private theorem Agrees.bind (a : Agrees rs reader slot limit s l) (name : String)
    {i : Nat} {v : Word} (lt : i < limit) (val : s.env i = v) :
    Agrees rs reader (bindSlot slot name i) limit s (l.put name v) := by
  refine ⟨?_,a.lt,a.length,a.span,a.data_eq⟩
  change Matches _ _ _ (values (l.locals.insert name v))
  rw [insert]
  exact a.mapped.bind name lt val

private def Entered (caller : Slots) (base reader : Nat) (target : String)
    (params : List String) (args : Args) (out : Image) : Prop :=
  ∀ (rs : Stream.Readers) (s : State) (env : Env), s.stopped = false →
    Matches caller base s env → lenSlot reader < base →
    (s.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length →
    ∃ t, Run rs out.code base out.limit s t ∧
      Agrees rs reader out.slot out.limit t
        (start (Stream.readAt rs reader) target params (args.run env).1)

private def enter (caller : Slots) (base reader : Nat) (target : String)
    (params : List String) (args : Args) :
    Except String {out : Image // Entered caller base reader target params args out} := do
  let ⟨out,ok⟩ ← arguments caller (fun _ => none) base params args
  let key := "len(" ++ target ++ ")"
  return ⟨{out with slot := bindSlot out.slot key (lenSlot reader)}, by
    intro rs s env live m lt hlen
    obtain ⟨t,run,mt⟩ := ok rs s env {} live m (by intro _ _ h; contradiction)
    have below := Nat.lt_of_lt_of_le lt run.le
    have len := (congrArg BitVec.toNat (run.keep _ lt)).trans hlen
    refine ⟨t,run,?_,below,len,rfl,rfl⟩
    let vars := (params.zip (args.run env).1).foldl
      (fun (m : Vars) p => m.insert p.1 p.2) {}
    change Matches _ _ _ (values (vars.insert key (.ofNat 32 (Stream.readAt rs reader).length)))
    rw [insert]
    apply mt.bind key below
    rw [← len]
    simp⟩

private def Executes {n : Nat} (b : Loan.Block) (l r : Loan.State n) : Prop :=
  ∀ k, ((b.compile n n).run Loan.sem l k).1 = r

private def Leaves {n : Nat} (out : Image) (t : State) (r : Loan.State n) : Prop :=
  match out.result with
  | none => r.flow = .active
  | some i => i < out.limit ∧ t.env i = r.result

private def Compiles (reader capacity : Nat) (slot : Slots) (base : Nat) (b : Loan.Block) (out : Image) :
    Prop :=
  ∀ (rs : Stream.Readers) (s : State) (l : Source rs reader),
    s.stopped = false → l.flow = .active → Agrees rs reader slot base s l →
    (Stream.readAt rs reader).length ≤ capacity →
    ∃ t r, Run rs out.code base out.limit s t ∧ Executes b l r ∧
      Agrees rs reader out.slot out.limit t r ∧ Leaves out t r

private theorem sequence {x y : Loan.Block} {a b : Image}
    (first : Compiles reader capacity slot base x a) (more : a.result = none)
    (second : Compiles reader capacity a.slot a.limit y b) :
    Compiles reader capacity slot base (.seq x y) {b with code := .seq a.code b.code} := by
  intro rs s l live active h short
  obtain ⟨t,m,run₁,exec₁,agree₁,next⟩ := first rs s l live active h short
  simp only [Leaves,more] at next
  obtain ⟨u,r,run₂,exec₂,agree₂,done⟩ := second rs t m run₁.live next agree₁ short
  refine ⟨u,r,run₁.seq run₂,?_,agree₂,done⟩
  intro k
  have step := exec₁ k
  unfold Loan.Block.compile at step
  simp only [Loan.Block.compile,Loan.Block.compileFor,Prog.run,Prog.thenRun,Loan.sem,
    step,next,beq_self_eq_true,ite_true,Sum.elim_inl]
  exact exec₂ _

private theorem seek {key dst : String} {e : Scalar.Expr} {pred : Wasm.Expr}
    (ok : ∀ (s : State) (env : Env) (n : Nat), Matches (bindSlot slot key (base+3)) n s env →
      pred.eval s.env = some (e.eval env)) :
    Compiles reader capacity slot base (.partition ⟨.target,key,e,dst⟩)
      ⟨Seek.code reader base pred capacity,bindSlot slot dst base,base+4,none⟩ := by
  intro rs s l live active h short
  let query : Loan.Query := ⟨.target,key,e,dst⟩
  let xs := Stream.readAt rs reader
  have test (t : State) (i : Nat) (same : ∀ j, j < base → t.env j = s.env j)
      (lt : i < xs.length) (item : t.env (base+3) = xs[i]?.getD 0) :
      ∃ v, pred.eval t.env = some v ∧ (v != 0) = l.accepts query i := by
    have saved : Matches slot (base+4) t l.env := by
      intro x j a
      obtain ⟨lo,val⟩ := h.mapped x j a
      exact ⟨by omega,(same j lo).trans val⟩
    have value : t.env (base+3) = l.read .target i := by
      rw [item]
      simp [xs] at lt ⊢
      simp [Loan.State.read,h.span,h.data_eq,lt,data,Vector.getD,Array.getD]
    exact ⟨_,ok _ _ _ (saved.bind key (Nat.lt_succ_self _) value),rfl⟩
  obtain ⟨t,eval,sink,running,keep,val⟩ :=
    Seek.correct rs s (l.accepts query) live h.length short test
  let pos := (Loan.Window.seek (l.accepts query) (Loan.bits xs.length) ⟨0,xs.length⟩).lo
  have run : Run rs (Seek.code reader base pred capacity) base (base+4) s t :=
    ⟨eval,sink,running,Nat.le_add_right _ _,keep⟩
  refine ⟨t,l.report query pos,run,?_,(h.keep run).bind dst (by omega) val,active⟩
  intro k
  have size : l.size query.src = xs.length := h.span
  have exec := Loan.Block.partition_run query xs.length l k
  rw [size] at exec
  exact exec

private theorem nested {target dst : String} {params : List String} {args : Args}
    {bill : Loan.Bound} {b : Loan.Block} {a body : Image} {i : Nat}
    (setup : Entered slot base reader target params args a)
    (child : Compiles reader capacity a.slot a.limit b body) (returned : body.result = some i) :
    Compiles reader capacity slot base
      (.inlineCall ⟨target,[],params,args,none,some dst,bill⟩ b)
      ⟨.seq a.code body.code,bindSlot slot dst i,body.limit,none⟩ := by
  intro rs s l live active h short
  let xs := Stream.readAt rs reader
  let c : Loan.Call := ⟨target,[],params,args,none,some dst,bill⟩
  obtain ⟨t,rt,ht⟩ := setup rs s l.env live h.mapped h.lt h.length
  obtain ⟨u,r,ru,exec,hu,done⟩ := child rs t _ rt.live rfl ht short
  simp only [Leaves,returned] at done
  have run := rt.seq ru
  refine ⟨u,l.put dst r.result,run,?_,(h.keep run).bind dst done.1 done.2,active⟩
  intro k
  have enter : (l.enter c).1 = start xs target params (args.run l.env).1 := by
    simp [Loan.State.enter,c,h.span,h.data_eq,start,xs]
  have same := hu.data_eq.trans h.data_eq.symm
  have inner := exec ((Usage.tick (args.cost+1)).cells.remaining k)
  unfold Loan.Block.compile at inner
  simp only [Loan.Block.compile,Loan.Block.compileFor,Prog.run,Prog.thenRun,Loan.sem]
  dsimp only [c,xs] at enter
  rw [enter,inner]
  simp only [Loan.State.leave,same]
  rfl

private def compile (reader capacity : Nat) (slot : Slots) (base : Nat) :
    (b : Loan.Block) → Except String {out : Image // Compiles reader capacity slot base b out}
  | .skip => return ⟨⟨.skip,slot,base,none⟩, by
      intro rs s l live active h _
      exact ⟨s,l,⟨rfl,rfl,live,Nat.le_refl _,fun _ _ => rfl⟩,fun _ => rfl,h,active⟩⟩
  | .act (.assign name e) => do
    let ⟨a,ok⟩ ← term slot e
    return ⟨⟨.set base a, bindSlot slot name base, base+1, none⟩, by
      intro rs s l live active h _
      have run : Run rs _ base _ s _ := Run.set live (ok _ _ _ h.mapped)
      exact ⟨_,l.put name (e.eval l.env),run,fun _ => rfl,
        (h.keep run).bind name (Nat.lt_succ_self _) (by simp [Wasm.store]),active⟩⟩
  | .act (.ret (some e)) => do
    let ⟨a,ok⟩ ← term slot e
    return ⟨⟨.set base a,slot,base+1,some base⟩, by
      intro rs s l live _ h _
      have run : Run rs _ base _ s _ := Run.set live (ok _ _ _ h.mapped)
      have h' := h.keep run
      exact ⟨_,l.act (.ret (some e)),run,fun _ => rfl,
        ⟨h'.mapped,h'.lt,h'.length,h'.span,h'.data_eq⟩,
        Nat.lt_succ_self _, by simp [Loan.State.result,Loan.State.act,Wasm.store]⟩⟩
  | .partition ⟨.target,key,e,dst⟩ => do
    let ⟨pred,ok⟩ ← term (bindSlot slot key (base+3)) e
    return ⟨_, seek ok⟩
  | .seq x y => do
    let ⟨a,first⟩ ← compile reader capacity slot base x
    if more : a.result = none then
      let ⟨b,second⟩ ← compile reader capacity a.slot a.limit y
      return ⟨_, sequence first more second⟩
    else throw "plugin queries require a single final return"
  | .inlineCall ⟨target,[],params,args,none,some dst,_⟩ b => do
    let ⟨a,setup⟩ ← enter slot base reader target params args
    let ⟨body,child⟩ ← compile reader capacity a.slot a.limit b
    match returned : body.result with
    | some _ => return ⟨_, nested setup child returned⟩
    | none => throw "nested plugin query must return a word"
  | .inlineCall .. => throw "nested plugin query needs one full array and a word destination"
  | _ => throw "plugin queries support only assignments, partitions, calls and a final word return"

private def Correct (slot : Slots) (base reader : Nat) (f : Loan.Func) (args : Args)
    (capacity : Nat) (out : Code × Nat × Nat) : Prop :=
  ∀ (rs : Stream.Readers) (s : State) (env : Env), s.stopped = false →
    Matches slot base s env → lenSlot reader < base →
    (s.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length →
    (Stream.readAt rs reader).length ≤ capacity →
    ∃ t, out.1.eval rs s = some t ∧ t.sink = s.sink ∧ t.stopped = false ∧
      (∀ j, j < base → t.env j = s.env j) ∧
      t.env out.2.1 = (f.run (Stream.readAt rs reader) [] (args.run env).1).2

private def checked (slot : Slots) (base reader : Nat) (f : Loan.Func) (args : Args)
    (capacity : Nat) :
    Except String {out : Code × Nat × Nat // Correct slot base reader f args capacity out} := do
  unless f.readOnly && f.readers.isEmpty && f.returnsWord do
    throw s!"plugin query '{f.name}' needs one read-only array and a word result"
  let ⟨a,setup⟩ ← enter slot base reader f.target f.params args
  let ⟨body,child⟩ ← compile reader capacity a.slot a.limit f.body
  match returned : body.result with
  | none => throw s!"plugin query '{f.name}' must return a word"
  | some i =>
    return ⟨(.seq a.code body.code,i,body.limit), by
      intro rs s env live m lt hlen short
      obtain ⟨t,rt,ht⟩ := setup rs s env live m lt hlen
      obtain ⟨u,r,ru,exec,_,done⟩ := child rs t _ rt.live rfl ht short
      have run := rt.seq ru
      refine ⟨u,run.eval,run.sink,run.live,run.keep,?_⟩
      simp only [Leaves,returned] at done
      let xs := Stream.readAt rs reader
      let actual := (args.run env).1
      have init : f.initial xs [] actual = start xs f.target f.params actual := by
        simp [Loan.Func.initial,start,data]
      rw [Loan.Func.run,(f.execute_refines xs [] actual).1,init]
      exact done.2.trans (congrArg Loan.State.result (exec 0).symm)⟩

/-- Compile an immutable query. Nested calls search the same reader, so
its capacity bounds every search loop. The second and third components
are the result local and the next free slot. The plugin layout checks
all local indices after combining the code with its caller. -/
def lower (slot : String → Option Nat) (base reader : Nat) (f : Loan.Func) (args : Scalar.Args)
    (capacity : Nat) : Except String (Code × Nat × Nat) :=
  (checked slot base reader f args capacity).map Subtype.val

/-- Full loan semantics, with no prefix or sortedness premise. The query
preserves the entire sink and every local below the supplied scratch area. -/
theorem correct {slot base reader f args capacity p result limit}
    (ok : lower slot base reader f args capacity = .ok (p,result,limit))
    (rs : Stream.Readers) (s : State) (env : Scalar.Env) (live : s.stopped = false)
    (known : ∀ x i, slot x = some i → s.env i = env x)
    (bound : ∀ x i, slot x = some i → i < base) (lt : lenSlot reader < base)
    (hlen : (s.env (lenSlot reader)).toNat = (Stream.readAt rs reader).length)
    (short : (Stream.readAt rs reader).length ≤ capacity) :
    ∃ t, p.eval rs s = some t ∧ t.sink = s.sink ∧ t.stopped = false ∧
      (∀ j, j < base → t.env j = s.env j) ∧
      t.env result = (f.run (Stream.readAt rs reader) [] (args.run env).1).2 := by
  unfold lower at ok
  cases h : checked slot base reader f args capacity with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    rw [h] at ok
    have eq : pair.val = (p,result,limit) := Except.ok.inj ok
    have proof := pair.property
    rw [eq] at proof
    exact proof rs s env live (fun x i a => ⟨bound _ _ a,known _ _ a⟩) lt hlen short

end Lorenz.Plugin.Query
