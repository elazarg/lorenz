import Lorenz.Request

/-!
# Delegating a named resource

A pool supplies one owner per unit of account and receives those owners
back at the end. Intermediate code may only subdivide, join or spend.
All three operations work under the usual products, sums and calls.
-/
namespace Lorenz.Named
open Static Store Scalar.Parse

structure Grant where
  tag : String
  key : String
  amount : Nat
  deriving Repr, DecidableEq

namespace Grant

def fields (gs : List Grant) : Fields := gs.map fun g => (g.key, .quota g.tag)

/-- The parser retains the facts needed to interpret a balance as a
word. Uniqueness is required even for a zero grant. -/
structure Valid (gs : List Grant) : Prop where
  tags : (gs.map Grant.tag).Nodup
  keys : (gs.map Grant.key).Nodup
  amounts : ∀ g ∈ gs, g.amount < 2^32
  count : gs.length ≤ 64

private theorem emptyValid : Valid [] := ⟨.nil,.nil,by simp,by decide⟩

private theorem Valid.reverse {gs : List Grant} (v : Valid gs) : Valid gs.reverse :=
  ⟨by rw [List.map_reverse, (List.reverse_perm _).nodup_iff]; exact v.tags,
   by rw [List.map_reverse, (List.reverse_perm _).nodup_iff]; exact v.keys,
   by simpa using v.amounts, by simpa using v.count⟩

private def entries : (room : Nat) → (gs : List Grant) → Valid gs → gs.length + room ≤ 64 →
    Parser {out : List Grant // Valid out}
  | 0, _, _, _ => throw "more than 64 quota grants"
  | room+1, gs, ok, fits => do
    expect "quota"
    let tag ← quotaLabel
    let key ← name
    if present : tag ∈ gs.map Grant.tag then
      throw s!"duplicate quota '{tag}', split the original grant"
    else if used : key ∈ gs.map Grant.key then
      throw s!"'{key}' is already live"
    else
      expect "="
      let literal ← pop
      let some w := Scalar.word? literal | throw s!"expected 32-bit grant for '{tag}', found '{literal}'"
      let next := (⟨tag,key,w.toNat⟩ : Grant) :: gs
      have nextOK : Valid next := by
        refine ⟨List.nodup_cons.mpr ⟨present,ok.tags⟩,List.nodup_cons.mpr ⟨used,ok.keys⟩,?_,?_⟩
        · exact List.forall_mem_cons.mpr ⟨w.isLt,ok.amounts⟩
        · simp only [next,List.length_cons]
          omega
      if ← accept ")" then return ⟨next.reverse,nextOK.reverse⟩
      expect ","
      entries room next nextOK (by simp only [next,List.length_cons]; omega)

private def checked : Parser {gs : List Grant // Valid gs} := do
  unless ← accept "with" do return ⟨[],emptyValid⟩
  expect "("
  entries 64 [] emptyValid (by decide)

def parse : Parser (List Grant) := Subtype.val <$> checked

theorem parse_valid {tokens gs rest locate} (h : parse.run tokens locate = .ok (gs,rest)) :
    Valid gs := by
  simp only [parse,Parser.run,EStateM.run,Functor.map,EStateM.map] at h
  cases eq : checked tokens with
  | error e s => simp [eq] at h
  | ok x s =>
    simp [eq] at h
    exact h.1 ▸ x.property

def supply : (gs : List Grant) → Code .unit (layout (fields gs))
  | [] => .skip
  | g :: gs => .seq .unit (.seq (.first (.prim (.grant g.tag g.amount))) (.second (supply gs)))

def recover : (gs : List Grant) → Code (layout (fields gs)) .unit
  | [] => .skip
  | g :: gs => .seq (.first (.prim (.settle g.tag))) (.seq .swap (.seq .ununit (recover gs)))

end Grant

/-- Only the outer wrapper is allowed to introduce or settle a grant.
The cached check includes the selected implementations of calls. -/
structure Enclosed where
  grants : List Grant
  body : Code (layout (Grant.fields grants)) (layout (Grant.fields grants))
  internal : body.allowed .pool = true

def Enclosed.program : Enclosed → Block unitSize unitSize
  | ⟨[],body,_⟩ => body
  | ⟨g :: gs,body,_⟩ => .seq (Grant.supply (g :: gs)) (.seq body (Grant.recover (g :: gs)))

def quotaTag (xs : Fields) (key : String) : Except String (ULift.{1} String) := do
  let some ty := xs.lookup key | throw s!"unknown or consumed owner '{key}'"
  let .quota tag := ty | throw s!"'{key}' has type {typeName ty}, expected a quota"
  return ⟨tag⟩

/-- The general form of split returns a first-class choice. Its successful
payload lists the remainder first, then the requested portion. -/
def splitQuota (xs : Fields) (key : String) (e : Scalar.Expr) : Except String (Shift xs) := do
  let ⟨tag⟩ ← quotaTag xs key
  let k := Kind.quota tag
  let p ← pick key k xs
  return ⟨(key,.sum (.pair k k) k) :: p.rest,
    .seq (word xs e) (.seq (.second p.take) (.seq (group (layout p.rest) k)
      (.first (.prim (.splitQuota tag)))))⟩

/-- The conditional is precisely split, match, then unpack in the left arm. -/
def splitChoice (xs : Fields) (key : String) (e : Scalar.Expr) (part : String) :
    Except String (Choice xs) := do
  let p ← splitQuota xs key e
  let c ← casesOf p.ys key
  let left ← unpack c.left key key part
  return Choice.prepare p c left

theorem splitChoice.expansion {xs : Fields} {key part : String} {e : Scalar.Expr}
    {result : Choice xs} (ok : splitChoice xs key e part = .ok result) :
    ∃ p : Shift xs, splitQuota xs key e = .ok p ∧
    ∃ c : Choice p.ys, casesOf p.ys key = .ok c ∧
    ∃ u : Shift c.left, unpack c.left key key part = .ok u ∧ result = Choice.prepare p c u := by
  simp only [splitChoice,bind,Except.bind,pure,Except.pure] at ok
  cases hp : splitQuota xs key e <;> rw [hp] at ok <;> try contradiction
  rename_i p
  refine ⟨p,rfl,?_⟩
  cases hc : casesOf p.ys key <;> simp only [hc] at ok <;> try contradiction
  rename_i c
  refine ⟨c,rfl,?_⟩
  cases hu : unpack c.left key key part <;> simp only [hu] at ok <;> try contradiction
  exact ⟨_,rfl,(Except.ok.inj ok).symm⟩

def mergeQuota (xs : Fields) (part key : String) : Except String (Shift xs) := do
  if part == key then throw "merge requires two distinct quotas"
  let ⟨tag⟩ ← quotaTag xs key
  let k := Kind.quota tag
  let p ← pick key k xs
  let q ← pick part k p.rest
  return ⟨(key,k) :: q.rest, .seq p.take (.seq (.second q.take)
    (.seq (unassoc k k (layout q.rest)) (.first (.prim (.mergeQuota tag)))))⟩

end Lorenz.Named
