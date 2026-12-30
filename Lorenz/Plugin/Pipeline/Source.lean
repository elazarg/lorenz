import Lorenz.Plugin.Source
import Lorenz.Plugin.Pipeline.Mono
import Lorenz.Plugin.Pipeline.Extent

/-!
# A sequence of private passes

Only the first limit is external. Each following stage receives the
previous output as its first reader. Price it at that pass's certified
width, with the original external readers still available.
-/
namespace Lorenz.Plugin
open Scalar.Parse

namespace Pipeline

def stageLimit := Syntax.stageLimit

/-- Each stage receives the unused suffix of the external capacities,
prefixed after the first stage by the previous pass's reserved width.
A scalar limit leaves every list empty. -/
private def stagesFrom (lib : Modules.Library) (e : Entry) (fuel : Nat) :
    Parser Pipeline := do
  let cut := e.provider.readers.length
  let here := {e with caps := e.caps.take cut}
  unless ← accept "then" do return .last here
  match fuel with
  | 0 => throw s!"a plugin accepts at most {stageLimit} stages"
  | fuel + 1 =>
    let (f,names) ← Syntax.header lib
    if let some fields := f.rows.inputs.lookup 0 then
      let produced := e.provider.rows.output
      unless produced.isEmpty || produced == fields do
        throw s!"record fields from '{e.provider.name}' do not match the order required by '{f.name}'"
    if (← get).head? == some "upto" then throw "write 'upto' on the first stream only"
    if e.limit ≥ 2^32 then throw "intermediate reader limit must fit in 32 bits"
    let width := here.maxWidth
    let limit := max e.limit width
    if fuel + 2 < stageLimit && limit ≥ 2^32 then
      throw "intermediate reader limit must fit in 32 bits"
    let caps := if e.caps.isEmpty then [] else width :: e.caps.drop cut
    let next ← Syntax.stage f names limit caps
    return .more here (← stagesFrom lib next.val fuel)

def checkedStages (root : Modules.Project) (e : Entry) : Parser {c : Pipeline // c.Sized} := do
  let c ← stagesFrom root.lib e (stageLimit - 1)
  Syntax.checkArity e.caps c.readers
  if sized : c.Sized then return ⟨c,sized⟩
  throw "invalid intermediate reader capacities"

def readStages (root : Modules.Project) (terminal : {c : Pipeline // c.Sized} → Parser α) :
    Except String α :=
  Syntax.readWith root (checkedStages root) terminal

private def parseStages (root : Modules.Project) : Except String {c : Pipeline // c.Sized} :=
  readStages root pure

end Pipeline

/-- Ordinary single stages keep the direct ABI. A word-dependent
reservation uses the pipeline gate, even for one stage. -/
def parseProgram (root : Modules.Project) : Except String (Entry ⊕ Pipeline) := do
  let p ← Pipeline.parseStages root
  match p.val with
  | .last e => if e.wordIndex.isSome then return .inr (.last e) else return .inl e
  | .more e t => return .inr (.more e t)

theorem parseProgram_sized {root : Modules.Project} {c : Pipeline}
    (h : parseProgram root = .ok (.inr c)) : c.Sized := by
  simp only [parseProgram,bind,Except.bind] at h
  cases hp : Pipeline.parseStages root with
  | error _ => rw [hp] at h; contradiction
  | ok p =>
    obtain ⟨p,sized⟩ := p
    rw [hp] at h
    cases p with
    | last => dsimp only at h; split at h <;> cases h; exact sized
    | more => cases h; exact sized

namespace Pipeline
open Modules.Replacement

def parse (root : Modules.Project) : Except String Pipeline := do
  let .inr c ← parseProgram root | throw (root.site.report root.tail "expected a pipeline or an argument-dependent width")
  return c

theorem parse_sized {root : Modules.Project} {c : Pipeline} (h : parse root = .ok c) : c.Sized := by
  simp only [parse, bind, Except.bind] at h
  cases eq : parseProgram root with
  | error _ => rw [eq] at h; contradiction
  | ok a =>
    rw [eq] at h
    cases a <;> cases h
    exact parseProgram_sized eq

/-- Compare each stage's signature and prices, including the word position
used to cap each stage. A lower width
can lower the next stage's reservation, so compare only external capacities. -/
private def fits : Pipeline → Pipeline → Bool
  | .last e, .last f => e.wordIndex == f.wordIndex && streamFits e.provider f.provider
  | .more e a, .more f b =>
    e.wordIndex == f.wordIndex && (e.transfer == f.transfer &&
      (streamFits e.provider f.provider && fits a b))
  | _, _ => false

def covers (a b : Pipeline) : Bool :=
  decide (b.limit ≤ a.limit ∧ a.caps = b.caps) && fits a b

private theorem handoff_le {e f : Entry} {ns : List Nat}
    (index : e.wordIndex = f.wordIndex) (width : e.provider.widthAt ns ≤ f.provider.widthAt ns)
    (args : List Scalar.Word) : e.handoffWidth ns args ≤ f.handoffWidth ns args := by
  simp only [Entry.handoffWidth,index]
  split <;> omega

private theorem fits_sound {a b : Pipeline} (h : fits a b = true) :
    a.readers = b.readers ∧ a.params = b.params ∧ a.stages = b.stages ∧
    ∀ ns args, (a.amounts ns args).1 ≤ (b.amounts ns args).1 ∧
      (a.amounts ns args).2.Le (b.amounts ns args).2 := by
  induction a generalizing b with
  | last e =>
    cases b with
    | more => contradiction
    | last f =>
      obtain ⟨index,h⟩ := Bool.and_eq_true_iff.mp h
      have sig := (streamFits_sound h).1
      refine ⟨congrArg Signature.readers sig,congrArg Signature.words sig,rfl,?_⟩
      intro ns args
      obtain ⟨time,room⟩ := streamFitsAt_sound h ns
      exact ⟨time,Scratch.single_mono (handoff_le (e := e) (f := f) (eq_of_beq index) room args)⟩
  | more e a ih =>
    cases b with
    | last => contradiction
    | more f b =>
      obtain ⟨index,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨cost,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      have sig := (streamFits_sound head).1
      have cut : e.provider.readers.length = f.provider.readers.length := congrArg Signature.readers sig
      have words : e.provider.params.length = f.provider.params.length := congrArg Signature.words sig
      obtain ⟨rd,paramsEq,stagesEq,le⟩ := ih tail
      refine ⟨by simp [readers,cut,rd],by simp [params,words,paramsEq],by simp [stages,stagesEq],?_⟩
      intro ns args
      let n := f.provider.readers.length
      let restArgs := args.drop f.provider.params.length
      obtain ⟨time,room⟩ := streamFitsAt_sound head (ns.take n)
      have width := handoff_le (e := e) (f := f) (eq_of_beq index) room args
      have rest := le (e.handoffWidth (ns.take n) args :: ns.drop n) restArgs
      have mono := b.amounts_mono (ns.drop n) restArgs width
      simp only [amounts,cut,words]
      exact ⟨Nat.add_le_add (Nat.add_le_add time (Nat.le_trans rest.1 mono.1))
          (Entry.transferSteps_le (eq_of_beq cost) width),
        Scratch.prepend_mono width (rest.2.trans mono.2)⟩

theorem quote_le {a b : Pipeline} (h : a.covers b = true) (ns : List Nat) (args : List Scalar.Word) :
    (a.quote ns args).steps ≤ (b.quote ns args).steps ∧
    (a.quote ns args).cells ≤ (b.quote ns args).cells := by
  obtain ⟨_,_,same,le⟩ := fits_sound (Bool.and_eq_true_iff.mp h).2
  simp only [quote,same]
  exact ⟨Nat.add_le_add_right (le ns args).1 _,Nat.add_le_add_left (le ns args).2.2 _⟩

theorem covers_sound {a b : Pipeline} (h : a.covers b = true) :
    a.readers = b.readers ∧ a.params = b.params ∧
    ∀ ns args budget, b.admitted ns args budget = true → a.admitted ns args budget = true := by
  have ⟨bound,same⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨r,p,_⟩ := fits_sound (Bool.and_eq_true_iff.mp h).2
  refine ⟨r,p,?_⟩
  intro ns args budget accepted
  obtain ⟨len,steps,cells,frame⟩ := (b.admitted_iff ns args budget).mp accepted
  obtain ⟨work,room⟩ := quote_le h ns args
  exact (a.admitted_iff ns args budget).mpr ⟨same.symm ▸ Caps.within_mono len bound,
    Nat.le_trans work steps, Nat.le_trans room cells, frame⟩

theorem same_gates {a b : Pipeline} (ab : a.covers b = true) (ba : b.covers a = true)
    (ns : List Nat) (args : List Scalar.Word) (budget : Budget) :
    a.admitted ns args budget = b.admitted ns args budget :=
  Bool.eq_iff_iff.mpr ⟨(covers_sound ba).2.2 ns args budget, (covers_sound ab).2.2 ns args budget⟩

end Pipeline
end Lorenz.Plugin
