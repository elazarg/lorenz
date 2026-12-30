import Lorenz.Plugin.Lookup.Protocol
import Lorenz.Plugin.Delivery.Reserve

/-! A validated producer authorizes a bounded list of queries.
Only the filled records reach the first consumer. No later stage
can repeat a query or spend its credit again. -/
namespace Lorenz.Plugin.Lookup
open Scalar

structure Receipt where
  queries : List Query
  publication : Delivery.Receipt
  deriving Repr, DecidableEq

def Receipt.spent (r : Receipt) := r.queries.length + r.publication.spent

def Receipt.remaining (r : Receipt) (calls : Nat) := calls - r.spent

def stopped (why : Stop) (qs : List Query := []) : Receipt :=
  ⟨qs,why.status,none,[]⟩

def denied : Receipt := ⟨[],some 0,none,[]⟩

def send (t : Pipeline) (rs : Stream.Readers) (args : List Word) (ys : List Word) : Publication :=
  ((t.offer (ys :: rs) args).map Publication.offer).getD .invalid

def after (ports : Ports) (t : Pipeline) (rs : Stream.Readers) (args : List Word)
    (calls : Nat) (host : Delivery.Host) (r : Scan (List Word)) : Receipt :=
  match r.result with
  | .stop why => stopped why r.queries
  | .done ys => ⟨r.queries,Delivery.finish ports (send t rs args ys) (r.remaining calls) host⟩

def action (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (calls : Nat) (lookup : Host) (host : Delivery.Host) : Receipt :=
  match c with
  | .last _ => stopped .malformed
  | .more e t =>
    match e.offer (rs.take e.provider.readers.length) (args.take e.provider.params.length) with
    | none => stopped .malformed
    | some xs =>
      after ports t (rs.drop e.provider.readers.length) (args.drop e.provider.params.length)
        calls host (fill s lookup xs calls)

def run (s : Spec) (ports : Ports) (c : Pipeline) (rs : Stream.Readers)
    (args : List Word) (b : Budget) (calls : Nat) (lookup : Host) (host : Delivery.Host) : Receipt :=
  if c.admitted (sizes rs) args b then action s ports c rs args calls lookup host else denied

/-- One shape check and, per record, a split, read, call and store.
The consumer's published price already covers the first publication. -/
def Spec.reserve (s : Spec) := 1 + 4 * s.limit

def Spec.calls (s : Spec) (ports : Ports) := s.limit + ports.count

end Lorenz.Plugin.Lookup
