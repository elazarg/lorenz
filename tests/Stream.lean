import Lorenz.Stream
import Lorenz.Stream.Meter
import Lorenz.Project

open Lorenz
open Scalar (Word)
open Stream

-- The second word of row zero has been committed. Row one is pending.
-- A large literal whose address would wrap to row one must miss.
private def amend (i : Word) : List Word × Word :=
  let sink := (((Sink.empty.push 5).push 6).finish 1).push 7
  let t := Fold.exec [] (RowAccess.update 2 1 (.lit i) "old" (.lit 9) "hit")
    {vars := [], sink := sink.push 8}
  (t.output.reverse, t.env "hit")

#guard amend 0 == ([5,6,7,8],0)
#guard amend 1 == ([5,6,7,9],1)
#guard amend 0x80000001 == ([5,6,7,8],0)

-- Include the field offset in the static check. At this upper bound
-- the first word of a triple just fits but the second would wrap.
private def ordinal : Scalar.Expr := .bin .min (.var "i") (.lit 0x55555555)
#guard RowAccess.direct 3 0 ordinal
#guard !RowAccess.direct 3 1 ordinal

-- Only the actual reader length is bounded at entry. An arbitrary
-- parameter with the same internal name must not inherit that fact.
private def tracked : Block :=
  .repeatWord "ctr" (.var "len(xs)") (.step (.emit (.lit 1)))

#guard (ScanCost.bySize ["xs"] [] tracked).isSome
#guard (ScanCost.bySize ["xs"] ["len(xs)"] tracked).isNone
#guard (ScanCost.bySize ["xs"] [] (.repeatWord "ctr" (.var "len(xs)")
  (.step (.assign "ctr" (.lit 1))))).isNone

private def readStream (source : String) (helpers : List Scalar.Helper := []) :
    Except String (Func × List String) := do
  let "stream" :: rest ← Scalar.lex source | throw "expected stream"
  Stream.parse helpers rest

private def exampleFile (name : String) : IO Func := do
  let (lib, tail) ← IO.ofExcept (← Modules.read s!"examples/{name}.lor")
  let [f] := lib.streams | throw (IO.userError s!"expected one stream from {name}")
  unless tail.head? == some "pool" do throw (IO.userError "pool not preserved")
  return f

private def inlineStream (s : String) (helpers : List Scalar.Helper := []) : IO Func := do
  let (f, tail) ← IO.ofExcept (readStream s helpers)
  unless tail.isEmpty do throw (IO.userError "tokens left over")
  return f

private def checkPass (f : Func) (rs : Readers) (args : List Word)
    (expected : List Word) (result : Word) (width cost : Nat) : IO Unit := do
  let n := rs.foldl (fun best xs => max best xs.length) 0
  let (out, ret) := f.run rs args
  unless out == expected && ret == result do
    throw (IO.userError s!"{f.name} got {out}, returned {ret}")
  let pass := f.pass rs args
  let actual := pass.2.steps.peak
  let peak := pass.1.sink.high
  unless width == f.width n && out.length ≤ peak && peak ≤ width && cost == f.cost n && actual ≤ cost do
    throw (IO.userError s!"{f.name} n={n} work={actual}/{f.cost n} {f.formula}, width={f.width n} {f.widthFormula}")

private def reject (s : String) (reason := "") : IO Unit := do
  let .error msg := readStream s | throw (IO.userError s!"accepted invalid program {s}")
  unless msg.contains reason do throw (IO.userError s!"unexpected rejection {msg}")

private def exitWidths : IO Unit := do
  -- A successful search writes once and breaks only the inner scan.
  let policy := "budget steps 8*len(a)*len(b) + 2*len(a) + 1 width len(a)"
  let src := "stream firstMatch(mut array d, array a, array b) " ++ policy ++ " {
      for x in a {
        for y in b { if x == y { emit d y; break; } }
      }
    }"
  let search ← inlineStream src
  -- The old product still costs zero with an empty table. Without an
  -- explicit width, the common estimate still counts all pairs.
  let product ← inlineStream (src.replace "width len(a)" "width len(a)*len(b)")
  let inferred ← inlineStream (src.replace policy "steps infer")
  unless product.widthAt [3,0] == 0 && product.widthAt [3,2] == 6 &&
      search.widthAt [3,0] == 3 && inferred.widthAt [3,2] == 9 do
    throw (IO.userError "a published or inferred width changed")
  let cases : Readers := [[],[0],[1,1,1],[0,2,1],[3,0,2,2]]
  for a in cases do
    for b in cases do
      let ns := [a.length,b.length]
      let out := a.filter b.contains
      let pass := search.pass [a,b] []
      unless pass.1.output.reverse == out && pass.1.sink.high == out.length &&
          search.widthAt ns == a.length && search.costAt ns == 8*a.length*b.length+2*a.length+1 do
        throw (IO.userError "inner exit changed the work or width of a search")
  reject (src.replace "break;" "") "width estimate"
  reject (src.replace "width len(a)" "width len(b)") "width estimate"
  reject (src.replace "width len(a)" "width 1") "width estimate"
  reject (src.replace "8*len" "7*len") "pass step estimate"
  reject ((src.replace "8*len" "20*len").replace "break;" "emit d y; finish d 0; break;") "width estimate"
  reject (src.replace "break; }" "break; } else { emit d x; }") "width estimate"

  -- An inner break can reach the next outer visit. Only a silent
  -- inner scan leaves the outer loop eligible for a single write.
  let nested := "stream outer(mut array d, array a, array b)
    budget steps 20*n*n + 20*n + 2 width 1 {
      for x in a {
        for y in b { if y { break; } }
        if x { emit d x; break; }
      }
    }"
  let first ← inlineStream nested
  checkPass first [[0,0,5],[1]] [] [5] 0 1 242
  reject (nested.replace "if y { break; }" "if y { emit d y; break; }") "width estimate"

  let once ← inlineStream "stream first(mut array d, array a, array b)
    budget steps 40*n + 3 width 2 {
      for x in a, y in b { emit d y; break; }
      for x in a, y in b prefer x <= y as z { if z { emit d z; break; } }
    }"
  checkPass once [[0,3,4],[1,5]] [] [1,1] 0 2 123
  let discard ← inlineStream "stream rewind(mut array d, array a)
    budget steps 10*n + 1 width 1 {
      for x in a { if x { emit d x; finish d 0; break; } }
    }"
  let sink := (discard.pass [[0,0,3,9]] []).1.sink
  unless sink.data.isEmpty && sink.high == 1 do
    throw (IO.userError "rewind lost the peak before a break")

def main : IO Unit := do
  exitWidths
  let stop ← inlineStream "stream untilZero(mut array d, array a) steps infer {
    for x in a { if x == 0 { break; } emit d x; }
    emit d 7;
  }"
  checkPass stop [[5,0,8]] [] [5,7] 0 4 18
  unless stop.fitsSteps [[5,0,8]] [] 10 && !stop.fitsSteps [[5,0,8]] [] 9 do
    throw (IO.userError "early exit changed the fuel threshold")
  let nestedStop ← inlineStream "stream nestedStop(mut array d, array a) steps infer {
    for x in a {
      for y in a { if y == x { break; } emit d y; }
      if x == 3 { break; } else if x == 1 { emit d 8; }
    }
    emit d 9;
  }"
  unless (nestedStop.run [[1,3,4]] []).1 == [8,1,9] do
    throw (IO.userError "break escaped its nearest scan")
  let pairs ← inlineStream "stream pairs(mut array d, array a, array b) steps infer {
    for x in a, y in b { if x == y { break; } emit d x; }
    for x in a, y in b prefer x < y as z { if z > 2 { break; } emit d z; }
  }"
  unless (pairs.run [[1,3,4],[2,3,5]] []).1 == [1,1,2] do
    throw (IO.userError "zip or merge continued after break")
  reject "stream invalid(mut array d) steps infer { if 1 { break; } }"
  let segments ← inlineStream "stream parts(mut array d, array a) steps infer {
    for x in a { emit d x; finish d x; }
    emit d 7; emit d 8; finish d 0;
    emit d 9;
  }"
  checkPass segments [[0,2,0,3]] [] [2,3,9] 0 7 29
  let state := (segments.pass [[0,2,0,3]] []).1.sink
  unless (state.mark,state.size,state.high) == (2,3,4) do
    throw (IO.userError "lost the committed prefix or the peak of a discarded segment")
  reject "stream wrong(mut array d, array a) steps infer { finish a 0; }"
  reject "stream missing(mut array d) steps infer { finish d; }"
  reject "stream cheap(mut array d) steps 4 width 0 { emit d 1; finish d 0; }"
  let frame ← exampleFile "framing"
  unless frame.formula == "(10*n + 9)" && frame.widthFormula == "(2*n + 2)" do
    throw (IO.userError "unexpected framing formulas")
  checkPass frame [[42,0,7]] [] [42,0,0,7,0,1] 3 8 39
  checkPass frame [[]] [] [0,1] 0 2 9
  let merge ← exampleFile "merge"
  checkPass merge [[1,4],[2,4,7]] [] [1,2,4,4,7] 0 6 43
  checkPass merge [[1,3,4],[]] [] [1,3,4] 0 6 43
  checkPass merge [[],[0]] [] [0] 0 2 15
  let gather ← exampleFile "gather"
  checkPass gather [[42,11],[1,3,0]] [] [11,42] 1 3 29
  checkPass gather [[],[0,4294967295]] [] [] 2 2 21
  for inputs in [([[4,5,6],[2,0,2]] : Readers), [[],[0,4294967295]], [[9],[1,0,1]]] do
    let used := (gather.pass inputs []).2.steps.peak
    unless gather.fitsSteps inputs [] used && !gather.fitsSteps inputs [] (used-1) do
      throw (IO.userError "indexed stream changed the exact fuel threshold")
  let zip ← inlineStream "stream dot(mut array d, array a, array b, word base) returns word steps infer {
    let sum = base;
    for x in a, y in b { emit d x * y; set sum = sum + x * y; }
    return sum;
  }"
  checkPass zip [[1,2,3],[2,4]] [10] [2,8] 20 3 41
  -- Zipping uses the left length. A merge may consume both inputs.
  let separate ← inlineStream "stream two(mut array d, array a, array b)
    budget steps 4*len(a) + 7*(len(a)+len(b)) + 2 width 2*len(a) + len(b) {
      for x in a, y in b { emit d x; }
      for x in a, y in b prefer x < y as z { emit d z; }
  }"
  for (a,b) in [([],[]),([1,4],[]),([],[2,5]),([1,4],[2,5,7])] do
    let ns := [a.length,b.length]
    let p := separate.pass [a,b] []
    unless separate.costAt ns == 11*a.length+7*b.length+2 &&
        separate.widthAt ns == 2*a.length+b.length && p.2.steps.peak ≤ separate.costAt ns &&
        p.1.sink.high ≤ separate.widthAt ns do throw (IO.userError "zip and merge lengths")
  let nested ← inlineStream "stream cross(mut array d, array a, array b) returns word steps infer {
    for x in a {
      for y in b { if x != y { emit d x + y; } }
    }
    return len(a) * len(b);
  }"
  checkPass nested [[1,2],[1,3]] [] [4,3,5] 4 4 45
  let concat ← inlineStream "stream both(mut array d, array a, array b) steps infer {
    for x in a { emit d x; }
    for x in b { emit d x; }
  }"
  checkPass concat [[1,2],[3]] [] [1,2,3] 0 4 14
  let roll ← inlineStream "stream roll(mut array d, word x) steps infer { emit d x + 1; }"
  checkPass roll [] [4294967295] [0] 0 1 4
  let tokens ← IO.ofExcept <| Scalar.lex "mix(word x) returns word steps infer { return x ^ 7; }"
  let (helper, _) ← IO.ofExcept (Scalar.parseHelper [] tokens)
  let mapped ← inlineStream "stream map(mut array d, array a) steps infer {
    for x in a { emit d mix(x); }
  }" [helper]
  checkPass mapped [[7,0]] [] [0,7] 0 2 (1 + 2*(3 + helper.cost))
  let header := "stream bad(mut array d, array a) steps infer { "
  for body in [
    "for x in a { set x = 1; }",
    "for x in d { emit d x; }",
    "for x in a { emit a x; }",
    "for x in a { } emit d x;",
    "emit d len(d);",
    "if index x = 0 in a { } else { emit d x; }",
    "if 0 { emit d missing; }",
    "let x = 0; for x in a {}",
    "for x in a, y in a prefer x <= y as z { emit d x; }",
    "return 0;",
    "let x = 0; let x = 1;"
  ] do reject (header ++ body ++ " }")
  reject "stream bad(mut array d, array d) steps infer {}"
  reject "stream bad(mut array d) returns word steps infer {}"
  reject "stream bad(mut array d) returns word steps infer { return 0; emit d 1; }"
  let inputs : Readers := [[], [0], [1], [0,0], [0,2], [1,2], [2,2,4], [1,3,5,7]]
  for a in inputs do
    for b in inputs do
      let n := max a.length b.length
      let merged := (a ++ b).mergeSort (· ≤ ·)
      checkPass merge [a,b] [] merged 0 (2*n) (14*n + 1)
      let selected := b.filterMap (fun i => a[i.toNat]?)
      checkPass gather [a,b] [] selected (BitVec.ofNat 32 (b.length - selected.length)) n (8*n + 5)
  IO.println "stream tests passed"
