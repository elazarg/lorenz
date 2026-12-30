import Lorenz.Owner.Script
import Std.Data.TreeMap.Basic

/-!
# Sharing repeated expressions in owner receipts

Test and receipt expressions often repeat the same calculation. Save a
value at its first use, making it available to subsequent tests and to
the reply along that path. Validate the entire proposal by substituting
out its local bindings and comparing with the original decision tree.
-/
namespace Lorenz.Owner.Script
open Scalar

private abbrev T := Term String
private abbrev Scope := String → T
private def readEnv (σ : Scope) (v : Env) : Env := fun k => (σ k).eval v

private def expand (σ : Scope) : (e : Expr) →
    Option {t : T // ∀ v, e.eval (readEnv σ v) = t.eval v}
  | .lit x => some ⟨.lit x, fun _ => rfl⟩
  | .var k => some ⟨σ k, fun _ => rfl⟩
  | .unary op e => do
    let ⟨x,h⟩ ← expand σ e
    return ⟨.unary op x, fun v => congrArg op.eval (h v)⟩
  | .bin op a b => do
    let ⟨x,hx⟩ ← expand σ a
    let ⟨y,hy⟩ ← expand σ b
    return ⟨.bin op x y, fun v => congr (congrArg op.eval (hx v)) (hy v)⟩
  | .select c a b => do
    let ⟨t,ht⟩ ← expand σ c
    let ⟨x,hx⟩ ← expand σ a
    let ⟨y,hy⟩ ← expand σ b
    return ⟨.select t x y, by
      intro v
      change (if c.eval _ != 0 then a.eval _ else b.eval _) = _
      simp only [ht,hx,hy,Term.eval]⟩
  | .call .. => none

private inductive Tree where
  | branch (test : T) (yes no : Tree)
  | reply (header : List T) (suffix : List (T × T))
  | deny
  deriving DecidableEq

private def Tree.eval : Tree → Env → Option (List Word)
  | .branch t y n, v => if t.eval v != 0 then y.eval v else n.eval v
  | .reply h s, v => some (h.map (·.eval v) ++
      s.flatMap (fun (n,x) => List.replicate (n.eval v).toNat (x.eval v)))
  | .deny, _ => none

private def expandHeader (σ : Scope) : (es : List Expr) →
    Option {ts : List T // ∀ v, es.map (·.eval (readEnv σ v)) = ts.map (·.eval v)}
  | [] => some ⟨[], fun _ => rfl⟩
  | e::es => do
    let ⟨t,h⟩ ← expand σ e
    let ⟨rest,ok⟩ ← expandHeader σ es
    return ⟨t::rest, by intro v; simp only [List.map_cons,h,ok]⟩

private def expandRuns (σ : Scope) : (es : List (Expr × Expr)) →
    Option {ts : List (T × T) // ∀ v,
      es.flatMap (fun (n,x) => List.replicate (n.eval (readEnv σ v)).toNat (x.eval (readEnv σ v))) =
      ts.flatMap (fun (n,x) => List.replicate (n.eval v).toNat (x.eval v))}
  | [] => some ⟨[], fun _ => rfl⟩
  | (n,x)::es => do
    let ⟨a,ha⟩ ← expand σ n
    let ⟨b,hb⟩ ← expand σ x
    let ⟨rest,ok⟩ ← expandRuns σ es
    return ⟨(a,b)::rest, by intro v; simp only [List.flatMap_cons,ha,hb,ok]⟩

/-- On the source side reject existing bindings. On the candidate side
substitute their definitions into each subsequent use. -/
private def tree (bindings : Bool) (σ : Scope) : (p : Script) →
    Option {t : Tree // ∀ v, p.eval (readEnv σ v) = t.eval v}
  | .bind key e next => do
    guard bindings
    let ⟨x,hx⟩ ← expand σ e
    let ⟨rest,ok⟩ ← tree bindings (fun k => if k = key then x else σ k) next
    return ⟨rest, by
      intro v
      rw [Script.eval,hx,← ok v]
      apply congrArg next.eval
      funext k
      simp only [put,readEnv]
      split <;> rfl⟩
  | .branch e yes no => do
    let ⟨t,h⟩ ← expand σ e
    let ⟨a,ha⟩ ← tree bindings σ yes
    let ⟨b,hb⟩ ← tree bindings σ no
    return ⟨.branch t a b, by intro v; simp only [Script.eval,Tree.eval,h,ha,hb]⟩
  | .reply header suffix => do
    let ⟨a,ha⟩ ← expandHeader σ header
    let ⟨b,hb⟩ ← expandRuns σ suffix
    return ⟨.reply a b, by intro v; simp only [Script.eval,Tree.eval,ha,hb]⟩
  | .deny => some ⟨.deny, fun _ => rfl⟩

-- Use structural keys so proposals can also be reduced by the kernel.
private def order : T → T → Ordering
  | .lit x, .lit y => compare x.toNat y.toNat
  | .var x, .var y => compare x y
  | .unary u x, .unary v y => (compare u.ctorIdx v.ctorIdx).then (order x y)
  | .bin u x a, .bin v y b =>
    (compare u.ctorIdx v.ctorIdx).then ((order x y).then (order a b))
  | .select c x a, .select d y b => (order c d).then ((order x y).then (order a b))
  | a,b => compare a.ctorIdx b.ctorIdx

private abbrev Table (α : Type) := Std.TreeMap T α order

/-- Count incoming edges of distinct expressions. Lowering min or max
duplicates both operands in the comparison and the select. -/
private def count (uses : Table Nat) (t : T) (weight : Nat := 1) : Table Nat :=
  if let some n := uses.get? t then uses.insert t (n+weight)
  else
    let m := uses.insert t weight
    match t with
    | .lit _ | .var _ => uses
    | .unary _ x => count m x
    | .bin op x y =>
      let k := if op == .min || op == .max then 2 else 1
      count (count m x k) y k
    | .select c x y => count (count (count m c) x) y

private def census (m : Table Nat) : Tree → Table Nat
  | .branch e a b => census (census (count m e) a) b
  | .reply h s => s.foldl (fun z r => count z r.2) (h.foldl (fun z e => count z e) m)
  | .deny => m

private structure Cache where
  names : Table String := {}
  pending : List (String × Expr) := []

private def Cache.wrap (c : Cache) (tail : Script) : Script :=
  c.pending.foldl (fun p (k,e) => .bind k e p) tail

-- Two uses of a simple binary already tie one set and two gets.
private def worth (n : Nat) (e : Expr) :=
  n ≥ 2 && (n ≥ 3 || e.cost > 3 || match e with
    | .bin .min .. | .bin .max .. => true
    | _ => false)

private def emit (uses : Table Nat) (t : T) : StateM Cache Expr := do
  if let some k := (← get).names.get? t then return .var k
  let e ← match t with
    | .lit x => pure (Expr.lit x)
    | .var k => pure (.var k)
    | .unary op x => Expr.unary op <$> emit uses x
    | .bin op x y => Expr.bin op <$> emit uses x <*> emit uses y
    | .select c x y => Expr.select <$> emit uses c <*> emit uses x <*> emit uses y
  if worth (uses.getD t 0) e then
    let c ← get
    let k := "$share" ++ toString c.names.size
    set (Cache.mk (c.names.insert t k) ((k,e)::c.pending))
    return .var k
  return e

private def propose (uses : Table Nat) (c : Cache) : Tree → Script
  | .branch t yes no =>
    let (e,d) := emit uses t c
    let sub := {d with pending := []}
    -- Separate live arms have independent use counts and can allocate
    -- the same local slots. A denying sibling adds no uses.
    let counts := fun other arm => match other with
      | Tree.deny => uses
      | _ => census {} arm
    d.wrap (.branch e (propose (counts no yes) sub yes) (propose (counts yes no) sub no))
  | .reply h s =>
    let (header,d) := h.mapM (emit uses) c
    -- Leave repeat counts intact to preserve every static upper bound.
    let (suffix,f) := s.mapM (m := StateM Cache)
      (fun (n,x) => do return ((emit {} n {}).1, ← emit uses x)) d
    f.wrap (.reply header suffix)
  | .deny => .deny

private def checked (p : Script) : {q : Script // ∀ v, q.eval v = p.eval v} :=
  let unchanged := (⟨p,fun _ => rfl⟩ : {q : Script // ∀ v, q.eval v = p.eval v})
  match tree false .var p with
  | none => unchanged
  | some ⟨a,ha⟩ =>
    let q := propose (census {} a) {} a
    match tree true .var q with
    | none => unchanged
    | some ⟨b,hb⟩ =>
      if eq : a = b then ⟨q, by
        intro v
        exact (hb v).trans ((congrArg (fun t => Tree.eval t v) eq.symm).trans (ha v).symm)⟩
      else unchanged

/-- Share pure expressions. Decline existing bindings, helper calls and
any proposal where a fresh local would capture a source variable. -/
def share (p : Script) : Script := (checked p).val

theorem share_ok (p : Script) (v : Env) : p.share.eval v = p.eval v :=
  (checked p).property v

end Lorenz.Owner.Script
