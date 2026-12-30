import Lorenz.Plugin.Source
import Lorenz.Plugin.Pipeline.Mono

/-!
# A sequence of private passes

Only the first limit is external. Each following stage receives the
previous output as its first reader. Price it at that pass's certified
width, with the original external readers still available.
-/
namespace Lorenz.Plugin
open Scalar.Parse

namespace Pipeline

def stageLimit := 64

/-- The tail's first reader may be longer than any external input.
Check the accumulated limit before applying another width formula.
The two-stage form retains its original source pricing domain. -/
private def stagesFrom (lib : Modules.Library) (e : Entry) (fuel : Nat) :
    Parser {c : Pipeline // c.first = e ∧ c.Sized} := do
  unless ← accept "then" do return ⟨.last e,rfl,trivial⟩
  match fuel with
  | 0 => throw s!"a plugin accepts at most {stageLimit} stages"
  | fuel + 1 =>
    let (f,names) ← Syntax.header lib
    if (← get).head? == some "upto" then throw "write 'upto' on the first stream only"
    if e.limit ≥ 2^32 then throw "intermediate reader limit must fit in 32 bits"
    let limit := max e.limit (e.provider.width e.limit)
    if fuel + 2 < stageLimit && limit ≥ 2^32 then
      throw "intermediate reader limit must fit in 32 bits"
    let next ← Syntax.stage f names limit
    let rest ← stagesFrom lib next.val fuel
    return ⟨.more e rest.val,rfl,
      (congrArg Entry.limit rest.property.1).trans next.property,rest.property.2⟩

private def parseStages (root : Modules.Project) : Except String {c : Pipeline // c.Sized} :=
  Syntax.read root fun e => do
    let c ← stagesFrom root.lib e (stageLimit - 1)
    return ⟨c.val,c.property.2⟩

end Pipeline

/-- Keep the direct entry for a single stage, including its existing ABI. -/
def parseProgram (root : Modules.Project) : Except String (Entry ⊕ Pipeline) := do
  let p ← Pipeline.parseStages root
  match p.val with
  | .last e => return .inl e
  | .more e t => return .inr (.more e t)

theorem parseProgram_sized {root : Modules.Project} {c : Pipeline}
    (h : parseProgram root = .ok (.inr c)) : c.Sized := by
  simp only [parseProgram,bind,Except.bind] at h
  cases hp : Pipeline.parseStages root with
  | error _ => rw [hp] at h; contradiction
  | ok p =>
    obtain ⟨p,sized⟩ := p
    rw [hp] at h
    cases p <;> cases h
    exact sized

namespace Pipeline
open Modules.Replacement

def parse (root : Modules.Project) : Except String Pipeline := do
  let .inr c ← parseProgram root | throw (root.site.report root.tail "expected a multi-stage plugin")
  return c

theorem parse_sized {root : Modules.Project} {c : Pipeline} (h : parse root = .ok c) : c.Sized := by
  simp only [parse, bind, Except.bind] at h
  cases eq : parseProgram root with
  | error _ => rw [eq] at h; contradiction
  | ok a =>
    rw [eq] at h
    cases a <;> cases h
    exact parseProgram_sized eq

/-- Compare every stage's public signature and prices. A lower intermediate
width also lowers the inferred limit of the next stage, so only the
external limit is compared separately. -/
private def fits : Pipeline → Pipeline → Bool
  | .last e, .last f => streamFits e.provider f.provider
  | .more e a, .more f b => streamFits e.provider f.provider && fits a b
  | _, _ => false

def covers (a b : Pipeline) : Bool :=
  decide (b.limit ≤ a.limit) && fits a b

private theorem fits_sound {a b : Pipeline} (h : fits a b = true) :
    a.readers = b.readers ∧ a.params = b.params ∧ a.stages = b.stages ∧
    ∀ ns, (a.amounts ns).1 ≤ (b.amounts ns).1 ∧ (a.amounts ns).2.Le (b.amounts ns).2 := by
  induction a generalizing b with
  | last e =>
    cases b with
    | more => contradiction
    | last f =>
      have sig := (streamFits_sound h).1
      refine ⟨congrArg Signature.readers sig,congrArg Signature.words sig,rfl,?_⟩
      intro ns
      obtain ⟨time,room⟩ := streamFitsAt_sound h ns
      exact ⟨time,Scratch.single_mono room⟩
  | more e a ih =>
    cases b with
    | last => contradiction
    | more f b =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      have sig := (streamFits_sound head).1
      have cut : e.provider.readers.length = f.provider.readers.length := congrArg Signature.readers sig
      have words : e.provider.params.length = f.provider.params.length := congrArg Signature.words sig
      obtain ⟨rd,paramsEq,stagesEq,le⟩ := ih tail
      refine ⟨by simp [readers,cut,rd],by simp [params,words,paramsEq],by simp [stages,stagesEq],?_⟩
      intro ns
      let n := f.provider.readers.length
      obtain ⟨time,width⟩ := streamFitsAt_sound head (ns.take n)
      have rest := le (e.provider.widthAt (ns.take n) :: ns.drop n)
      have mono := b.amounts_mono (ns.drop n) width
      simp only [amounts,cut]
      exact ⟨Nat.add_le_add time (Nat.le_trans rest.1 mono.1),
        Scratch.prepend_mono width (rest.2.trans mono.2)⟩

theorem quote_le {a b : Pipeline} (h : a.covers b = true) (ns : List Nat) :
    (a.quote ns).steps ≤ (b.quote ns).steps ∧ (a.quote ns).cells ≤ (b.quote ns).cells := by
  obtain ⟨_,_,same,le⟩ := fits_sound (Bool.and_eq_true_iff.mp h).2
  simp only [quote,same]
  exact ⟨Nat.add_le_add_right (le ns).1 _,Nat.add_le_add_left (le ns).2.2 _⟩

theorem covers_sound {a b : Pipeline} (h : a.covers b = true) :
    a.readers = b.readers ∧ a.params = b.params ∧
    ∀ ns budget, b.admitted ns budget = true → a.admitted ns budget = true := by
  have bound : b.limit ≤ a.limit := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨r,p,_⟩ := fits_sound (Bool.and_eq_true_iff.mp h).2
  refine ⟨r,p,?_⟩
  intro ns budget accepted
  obtain ⟨len,steps,cells,frame⟩ := (b.admitted_iff ns budget).mp accepted
  obtain ⟨work,room⟩ := quote_le h ns
  exact (a.admitted_iff ns budget).mpr ⟨Nat.le_trans len bound, Nat.le_trans work steps,
    Nat.le_trans room cells, frame⟩

theorem same_gates {a b : Pipeline} (ab : a.covers b = true) (ba : b.covers a = true)
    (ns : List Nat) (budget : Budget) : a.admitted ns budget = b.admitted ns budget :=
  Bool.eq_iff_iff.mpr ⟨(covers_sound ba).2.2 ns budget, (covers_sound ab).2.2 ns budget⟩

end Pipeline
end Lorenz.Plugin
