import Lorenz.Plugin.Delivery.Source
import Lorenz.Plugin.Lookup.Price

/-! A query can only be inserted at a private handoff. The consumer
takes the filled array as its first reader. -/
namespace Lorenz.Plugin.Lookup
open Scalar.Parse

structure Client extends Delivery.Client where
  lookup : Option Spec := none

def Client.priced (c : Client) : Entry ⊕ Pipeline :=
  match c.lookup,c.source with
  | some s,.inr t => .inr (price s c.ports t)
  | _,_ => c.toClient.priced

private def field (fields : List String) (named : Bool) : Parser Nat := do
  unless named do return ← amount
  let label ← name
  let some index := fields.idxOf? label | throw s!"unknown lookup field '{label}'"
  return index

private def edge (e : Entry) : Parser (Option Spec) := do
  unless ← accept "lookup" do return none
  let port ← name
  let fields := e.provider.rows.output
  let named := (← get).head? == some "key"
  if named && fields.isEmpty then throw "named lookup requires a record output"
  let stride ← if named then pure fields.length else do
    expect "stride"
    amount
  unless fields.isEmpty || fields.length == stride do
    throw s!"lookup stride {stride} disagrees with {fields.length} output fields"
  if stride == 0 then throw "lookup stride must be positive"
  if fits : stride ≤ 2^30 then
    expect "key"
    let key ← field fields named
    if read : key < stride then
      expect "into"
      let slot ← field fields named
      if write : slot < stride then
        expect "upto"
        let limit ← amount
        if bounded : limit ≤ 2^30 then
          unless (← get).head? == some "then" do
            throw "lookup needs a consumer after 'then'"
          return some ⟨port,stride,key,slot,limit,read,write,fits,bounded⟩
        else throw "lookup limit exceeds the WebAssembly word address space"
      else throw s!"lookup reply field {slot} is outside stride {stride}"
    else throw s!"lookup key field {key} is outside stride {stride}"
  else throw "lookup stride exceeds the WebAssembly word address space"

def parse (root : Modules.Project) : Except String Client :=
  Delivery.readWith root edge fun lookup c => do
    if let some s := lookup then
      if c.ports.names.contains s.name then
        throw s!"lookup name '{s.name}' is also a publication destination"
    return ⟨c,lookup⟩

end Lorenz.Plugin.Lookup
