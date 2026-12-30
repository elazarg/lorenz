import Lorenz.Stream.Fusion.Proposal

/-!
# Recognize a validation pass followed by a guarded processing pass

Reconstruct both original blocks and require exact equations. The
separate semantic check handles independence and validity. A probe
bound, reader number, private offset or return key is never inferred
from the file name, source spelling or another provider.
-/
namespace Lorenz.Stream.Fusion
open Scalar Fold

private def predicate (valid : String) : (p : Block) → Check {e : Expr // p = reject valid e}
  | .seq .skip (.branch (.cond e)
      (.seq (.seq .skip (.step (.assign k (.lit v)))) (.step .stop)) .skip) =>
    if h : k = valid ∧ v = 0 then
      return ⟨e,by rw [h.1,h.2]; rfl⟩
    else failure
  | _ => failure

private def address (x : String) (k : Nat) : (a : Expr) → Check (PLift
    (a = (if k = 0 then Expr.var x else .bin .add (.var x) (.lit (BitVec.ofNat 32 k)))))
  | .var y =>
    if h : k = 0 ∧ x = y then return ⟨by rw [h.1,h.2]; rfl⟩ else failure
  | .bin .add (.var y) (.lit v) =>
    if h : k ≠ 0 ∧ x = y ∧ v = BitVec.ofNat 32 k then
      return ⟨by rw [ite_eq_right h.1,h.2.1,h.2.2]⟩
    else failure
  | _ => failure

private def columns (i : Nat) (x : String) (k : Nat) :
    (d : Nat) → (b : Block) → Check {p : List String × Block //
      d = p.1.length ∧ b = Rows.bind i x p.2 k p.1}
  | 0,b => return ⟨([],b),rfl,rfl⟩
  | d+1,.branch (.probe j index key) a .skip => do
    visit
    let ⟨pos⟩ ← address x k index
    if same : j = i then
      let ⟨⟨ks,body⟩,count,inner⟩ ← columns i x (k+1) d a
      return ⟨(key::ks,body),congrArg Nat.succ count,by
        dsimp only at inner ⊢
        rw [same,pos,inner,Rows.bind]⟩
    else failure
  | _,_ => failure

private structure RecordScan where
  reader : Nat
  slot : String
  fields : List String
  body : Block

private def RecordScan.code (c : RecordScan) : Block :=
  let width := c.fields.length
  let move := Block.step (.assign c.slot (.bin .add (.var c.slot) (.lit (BitVec.ofNat 32 width))))
  let load := Rows.bind c.reader c.slot c.body 0 c.fields
  .seq (.step (.assign c.slot (.lit 0))) (.scan (.rows c.reader width) (load.seq move))

private def records : (b : Block) → Check {c : RecordScan // b = c.code}
  | .seq (.step (.assign x (.lit start))) (.scan (.rows i d)
      (.seq load (.step (.assign y (.bin .add (.var z) (.lit delta)))))) => do
    if h : 0 < d ∧ d ≤ 64 ∧ start = 0 ∧ y = x ∧ z = x ∧ delta = BitVec.ofNat 32 d then
      let ⟨⟨keys,body⟩,size,ok⟩ ← columns i x 0 d load
      return ⟨⟨i,x,keys,body⟩,by
        obtain ⟨_,_,zero,dest,src,step⟩ := h
        dsimp only at ok size
        rw [zero,dest,src,step,size,ok]
        rfl⟩
    else failure
  | _ => failure

private def pair (prior : Block) (valid : String) (gate : Expr) :
    (a b : Block) → Check {c : Proposal //
      Rule.tail valid gate (.seq prior a) b = c.original}
  | .scan (.each i x) check, .scan (.each j y) work => do
    let ⟨test,guard⟩ ← predicate valid check
    if same : i = j then
      return ⟨⟨prior,valid,gate,.words i x y,test,work⟩,by rw [← same,guard]; rfl⟩
    else failure
  | a,b => do
    let ⟨⟨i,x,ks,check⟩,left⟩ ← records a
    let ⟨⟨j,y,fs,work⟩,right⟩ ← records b
    let ⟨test,guard⟩ ← predicate valid check
    if same : i = j ∧ ks.length = fs.length then
      return ⟨⟨prior,valid,gate,.rows i x y ks fs,test,work⟩,by
        rw [left,right,guard,← same.1]
        simp only [RecordScan.code,← same.2]
        rfl⟩
    else failure

def extract : (b : Block) → Check {c : Proposal // b = c.original}
  | .seq (.seq (.seq prior a) (.branch (.cond gate) (.seq .skip b) .skip))
      (.step (.assign "$result" (.var valid))) => pair prior valid gate a b
  | _ => failure

/-- Cheap shape screen before the bounded slot and expression checks. -/
def candidate : Block → Bool
  | .seq (.seq (.seq _ a) (.branch (.cond _) (.seq .skip b) .skip))
      (.step (.assign "$result" (.var _))) =>
    match a,b with
    | .scan (.each i _) _,.scan (.each j _) _ => i == j
    | .seq _ (.scan (.rows i d) _),.seq _ (.scan (.rows j h) _) => i == j && d == h
    | _,_ => false
  | _ => false

def combine (test : Expr) (safe : Rule.RejectsZero test) (b : Block) :
    Check {p : Block // ∀ rs f, f.stopped = false →
      Rule.see test (exec rs b f) = Rule.see test (exec rs p f)} := do
  let ⟨c,original⟩ ← extract b
  let ⟨e,proof⟩ ← c.check test
  return ⟨c.combined e,by
    intro rs f live
    rw [original]
    exact c.checked safe proof rs f live⟩

end Lorenz.Stream.Fusion
