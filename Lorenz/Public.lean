import Lorenz.Project

/-!
# Public declarations

Render the signatures retained after module resolution. In particular, a
procedure's client, replacement check and next-turn quote all refer to the
same Signature. An optional resource summary shows the aggregate bounds
needed for pricing, without publishing field positions or private types.
-/
namespace Lorenz

namespace Static

/-- Resource information needed to price a loop and exclude the
delegation of an unrelated quota. Field order and paths stay private. -/
structure OwnerResources where
  storage : Storage
  quotas : List String
  deriving Repr, DecidableEq

private def Kind.tags : Kind → List String
  | .quota t => [t]
  | .pair a b | .sum a b => a.tags ++ b.tags
  | .sealed _ k => k.tags
  | _ => []

def Kind.resources (k : Kind) : OwnerResources :=
  ⟨k.storage, k.tags.eraseDups.mergeSort⟩

theorem Kind.resources_iff (k : Kind) (tag : String) :
    tag ∈ k.resources.quotas ↔ k.carries tag = true := by
  simp only [resources, List.mem_mergeSort, List.mem_eraseDups]
  induction k <;> simp [tags, carries, *]
  exact eq_comm

def OwnerResources.render (r : OwnerResources) : String :=
  let f := r.storage
  let fixed := if f.least = f.most then toString f.least else s!"{f.least}..{f.most}"
  let arrays := if f.arrays then "yes" else "no"
  s!"resources fixed={fixed} arrays={arrays} quotas=[{String.intercalate "," r.quotas}]"

end Static

theorem Named.Types.covers_resources {new old : Named.Types} (ok : new.covers old = true)
    {tag : String} {k : Static.Kind} (entry : (tag,k) ∈ old.entries) :
    (new.entries.lookup tag).map Static.Kind.resources = some k.resources := by
  have entries := (Bool.and_eq_true_iff.mp ok).2
  have same := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries _ entry)).1
  rw [beq_iff_eq.mp same]
  rfl

def Named.Signature.heading (sig : Named.Signature) : String :=
  let fields := fun (xs : Named.Fields) =>
    String.intercalate ", " (xs.map fun (key,ty) => s!"{Named.typeName ty} {key}")
  s!"{sig.key}({fields sig.params}) returns ({fields sig.results})"

namespace Modules

/-- The compact listing retains its price line for consumers that extract
bounds. The author view puts the declaration first and omits field counts. -/
structure PublicDecl where
  heading : String
  price : String := ""
  ensures : List String := []
  summary : String := ""

def PublicDecl.render (d : PublicDecl) (compact : Bool) : String :=
  let header := if d.price.isEmpty then d.heading
    else if compact then s!"{d.summary} {d.price}\n  signature {d.heading}"
    else s!"{d.heading}\n  {d.price}"
  String.intercalate "\n" (header :: d.ensures.map fun e => "  ensures " ++ e)

def PublicDecl.proc (sig : Named.Signature) : PublicDecl :=
  { heading := "proc " ++ sig.heading
    price := sig.bill.describe
    ensures := sig.clauses.map Fact.Clause.describe
    summary := s!"proc {sig.key} inputs={sig.params.length} outputs={sig.results.length}" }

private def wordFields (params : List String) := params.map ("word " ++ ·)

private def arrayHeading (kw name target : String) (readers params : List String)
    (returnsWord : Bool) (readOnly : Bool := false) (rows : Stream.RowLayout := {}) :=
  let suffix := fun labels : List String =>
    if labels.isEmpty then "" else " {" ++ String.intercalate ", " labels ++ "}"
  let out := (if readOnly then "array " else "mut array ") ++ target ++ suffix rows.output
  let inputs := readers.zipIdx.map fun (x,i) =>
    "array " ++ x ++ suffix ((rows.inputs.lookup i).getD [])
  let fields := [out] ++ inputs ++ wordFields params
  s!"{kw} {name}({String.intercalate ", " fields})" ++ if returnsWord then " returns word" else ""

def Project.declarations (p : Project) (resources : Bool := false) : List PublicDecl :=
  let ts := p.types
  let lib := p.lib
  let owners := ts.entries.reverse.map fun (tag,k) =>
    let facts := if resources then "\n  " ++ k.resources.render else ""
    { heading := ts.describe tag ++ facts : PublicDecl }
  let words := lib.words.map fun f =>
    { heading := s!"fn {f.name}({String.intercalate ", " (wordFields f.params)}) returns word"
      price := s!"steps={f.cost} result<={f.upper}{f.exactText}"
      summary := "word " ++ f.name : PublicDecl }
  let loans := lib.loans.map fun f =>
    { heading := arrayHeading "fn" f.name f.target f.readers f.params f.returnsWord f.readOnly
      price := s!"steps={f.formula}"
      summary := "loan " ++ f.name : PublicDecl }
  let streams := lib.streams.map fun f =>
    { heading := arrayHeading "stream" f.name f.target f.readers f.params f.returnsWord (rows := f.rows)
      price := s!"pass_steps={f.formula} width={f.widthFormula}"
      summary := "stream " ++ f.name : PublicDecl }
  owners ++ words ++ loans ++ streams ++ p.procs.reverse.map (PublicDecl.proc ·.signature)

def Project.describe (p : Project) (compact : Bool) (resources : Bool := false) : String :=
  String.intercalate (if compact then "\n" else "\n\n")
    ((p.declarations resources).map (·.render compact))

end Modules
end Lorenz
