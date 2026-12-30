import Proofs.TopKModel
import Lorenz.Proof
import Lorenz.Proof.Client
import Lorenz.Plugin.Chain.Source
import Lorenz.Stream.Append
import Lorenz.Stream.Repeat

/-! The two stages use the same bounded unsigned input and a shared quota. -/
namespace Lorenz.Library.TopK

def library := include_str "../lib/topk.lorlib"

def source : Named.Source :=
  ⟨"topk.lor", [("../../lib/topk.lorlib", library),
    ("topk.lor", include_str "../examples/plugins/topk.lor")]⟩

def client := (source.program? (P := fun _ => Plugin.Chain) Plugin.Chain.parse).get (by decide +kernel)

abbrev chain : Plugin.Chain := client.parsed

end Lorenz.Library.TopK
