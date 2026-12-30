import Lorenz.Plugin.Source
import Lorenz.Plugin.Chain.Usage

/-!
# A plugin with an optional second stream

Each stage independently inherits its provider's prices or fixes them
with a client budget. The second stage receives the intermediate words
as its first reader. Its remaining readers obey the external input limit.
-/
namespace Lorenz.Plugin
open Scalar.Parse

def parseAny (root : Modules.Project) : Except String (Sum Entry Chain) :=
  Syntax.read root fun first => do
    unless ← accept "then" do return .inl first
    let (f,readers) ← Syntax.header root.lib
    if (← get).head? == some "upto" then throw "write 'upto' on the first stream only"
    let limit := max first.limit (first.provider.width first.limit)
    let last ← Syntax.stage f readers limit
    if (← get).head? == some "then" then throw "a plugin accepts at most two streams"
    return .inr ⟨first,last.val,last.property⟩

namespace Chain
open Modules.Replacement

def parse (root : Modules.Project) : Except String Chain := do
  let .inr c ← parseAny root | throw (root.site.report root.tail "expected a two-stream plugin")
  return c

/-- Only the first limit is external. A narrower intermediate may lower
the second limit while still admitting every original input. -/
def covers (a b : Chain) : Bool :=
  a.first.covers b.first && streamFits a.last.provider b.last.provider

theorem quote_le {a b : Chain} (h : a.covers b = true) (ns : List Nat) :
    (a.quote ns).steps ≤ (b.quote ns).steps ∧ (a.quote ns).cells ≤ (b.quote ns).cells := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp h
  have same : a.cut = b.cut := (Entry.covers_sound first).1
  obtain ⟨work,room⟩ := streamFitsAt_sound (Bool.and_eq_true_iff.mp first).2 (ns.take b.cut)
  let rest := ns.drop b.cut
  let middle := a.first.provider.widthAt (ns.take b.cut)
  obtain ⟨time,space⟩ := streamFitsAt_sound last (middle :: rest)
  have steps := Nat.le_trans time (b.last.provider.costAt_cons_mono rest room)
  have cells := Nat.le_trans space (b.last.provider.widthAt_cons_mono rest room)
  unfold quote
  rw [same]
  exact ⟨Nat.add_le_add (Nat.add_le_add_right work 2) (Nat.add_le_add_right steps 4),
    Nat.add_le_add (Nat.add_le_add_left room _) cells⟩

theorem covers_sound {a b : Chain} (h : a.covers b = true) :
    a.readers = b.readers ∧ a.params = b.params ∧
    ∀ ns budget, b.admitted ns budget = true → a.admitted ns budget = true := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,j,_⟩ := Entry.covers_sound first
  have sig := (streamFits_sound last).1
  have k : a.last.provider.readers.length = b.last.provider.readers.length :=
    congrArg Signature.readers sig
  have l : a.last.provider.params.length = b.last.provider.params.length :=
    congrArg Signature.words sig
  refine ⟨by simp [readers,cut,i,k], by simp [params,splitAt,j,l], ?_⟩
  intro ns budget accepted
  have bound : b.limit ≤ a.limit := of_decide_eq_true (Bool.and_eq_true_iff.mp first).1
  obtain ⟨len,steps,cells,frame⟩ := (b.admitted_iff ns budget).mp accepted
  obtain ⟨work,room⟩ := quote_le h ns
  exact (a.admitted_iff ns budget).mpr ⟨Nat.le_trans len bound, Nat.le_trans work steps,
    Nat.le_trans room cells, frame⟩

theorem same_gates {a b : Chain} (ab : a.covers b = true) (ba : b.covers a = true)
    (ns : List Nat) (budget : Budget) : a.admitted ns budget = b.admitted ns budget :=
  Bool.eq_iff_iff.mpr ⟨(covers_sound ba).2.2 ns budget, (covers_sound ab).2.2 ns budget⟩

end Chain
end Lorenz.Plugin
