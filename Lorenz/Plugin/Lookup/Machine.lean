import Lorenz.Plugin.Lookup.Memory
import Lorenz.Plugin.Lookup.Tally

/-!
# Query execution in the pipeline wrapper

The producer exposes its retained length. Only a valid result enters the
query loop. A successful loop leaves that length unchanged, replaces the
call grant with its balance and forwards the modified memory to the next
helper. An interrupted or failed query never enters that helper.
-/
namespace Lorenz.Plugin.Lookup
open Wasm (Word Env Cost)
open Memory (Words Machine)
open Pipeline (Image Route Region Watch)
open Lorenz.Stream (Readers)

/-- Consumer watches depend on the *filled* records. A changed field
can change the scratch high-water mark or stop a later helper. -/
def consumerRegions (t : Pipeline) (rest : Route) (rs : Readers) (args : List Word)
    (r : Scan (List Word)) : List Region :=
  match r.result with
  | .stop _ => []
  | .done ys => t.regions rest (ys :: rs) args

def regions (s : Spec) (lookup : Host) (calls : Word) (c : Pipeline) (route : Route)
    (rs : Readers) (args : List Word) : List Region :=
  match c, route with
  | .more e t, .more a rest =>
    let left := rs.take e.provider.readers.length
    let xs := args.take e.provider.params.length
    let sent := e.provider.run left xs
    ⟨a.plan,sizes left,(e.provider.pass left xs).1.sink.high⟩ ::
      (if sent.2 = 0 then [] else
        consumerRegions t rest (rs.drop e.provider.readers.length) (args.drop e.provider.params.length)
          (fill s lookup sent.1 calls.toNat))
  | _, _ => []

def watch (s : Spec) (lookup : Host) (calls : Word) (c : Pipeline) (m : Image)
    (rs : Readers) (args : List Word) : Watch :=
  (regions s lookup calls c m.route rs args).map Region.access

/-- The first input length local doubles as the cursor. Its final value
is the end position, and only the middle local supplies the next length. -/
def resumeEnv (w : Env) (middle : Nat) (n calls : Word) : Env :=
  Wasm.store (Wasm.store (Wasm.store w middle n) 0 n) 4 calls

def afterVisit (ports : Ports) (rest : Route) (middle : Nat) (w : Env) (n : Word)
    (r : Scan Words) (host : Delivery.Host) (mask : Watch) : Option Receipt × Cost :=
  match r.result with
  | .stop why => (some (stopped why r.queries), r.charge)
  | .done mem =>
    let calls := balance r (w 4)
    let env := resumeEnv w middle n calls
    let next := rest.execute middle (Delivery.primary ports host) env mem mask
    let reply := Delivery.continueMeter ports calls host next
    (reply.1.map (Receipt.mk r.queries), appendCost r.charge reply.2)

def execute (s : Spec) (ports : Ports) (route : Route) (middle : Nat) (w : Env)
    (mem : Words) (lookup : Host) (host : Delivery.Host) (mask : Watch) : Option Receipt × Cost :=
  match route with
  | .last _ => (none,Memory.zero)
  | .more a rest =>
    let z := Memory.meter a.plan (a.enter w mem) (mask.headD {})
    match z.1 with
    | none => (none,appendCost a.fee z.2)
    | some out =>
      if out.env a.plan.result = 0 then
        (some (stopped .malformed),a.forward z.2 Memory.ret)
      else
        let n := out.env a.plan.slots
        let r := visit s lookup a.plan.scratch n.toNat (w 4).toNat out.mem
        let next := afterVisit ports rest middle w n r host mask.tail
        (next.1,a.forward z.2 next.2)

def dispatch (s : Spec) (ports : Ports) (m : Image) (before : Machine)
    (lookup : Host) (host : Delivery.Host) (mask : Watch := []) : Option Receipt × Cost :=
  let g := Memory.gateMeter m.gate before.env m.saves
  match g.1 with
  | none => (none,g.2)
  | some false => (some denied,g.2)
  | some true =>
    let w := Saves.values (m.gate.gateEnv before.env) m.gate.arity m.saves.all
    let r := execute s ports m.route m.middle w before.mem lookup host mask
    (r.1,appendCost g.2 r.2)

end Lorenz.Plugin.Lookup
