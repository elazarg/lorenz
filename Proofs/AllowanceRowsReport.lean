import Proofs.AllowanceRowsSource
import Proofs.AllowanceReport
import Lorenz.Stream.RowMap

/-! The row consumer offers each payee, total and exact remaining limit.
A bad row withholds the entire report, including any earlier payments. -/
namespace Lorenz.Library.Allowance.Records
open Lorenz.Stream Lorenz.Stream.Fold Scalar

private def convert (r : Rows.Triple) : Option (List Word) :=
  if r.2.1 ≤ r.2.2 then some [r.1, r.2.1, r.2.2 - r.2.1] else none

private def keys := ["r.payee","r.total","r.limit"]

private def visit : Block :=
  let check := Test.cond (.bin .gt (.var "r.total") (.var "r.limit"))
  let fail := Block.seq (.seq .skip (.step (.assign "valid" (.lit 0)))) (.step .stop)
  let out := Block.seq (.seq .skip (.step (.emit (.var "r.payee"))))
    (.step (.emit (.var "r.total")))
  .seq (.seq .skip (.branch check fail .skip))
    (.seq out (.step (.emit (.bin .sub (.var "r.limit") (.var "r.total")))))

private theorem body : consumerBody = RowMap.body "rows" "valid" 15 keys visit := by kernel_rfl

open scoped Fold.Steps in
private theorem one (rs : Readers) : ImplementsRows rs keys none visit Rows.words
    (RowMap.Holds "valid") (RowMap.step convert) := by
  rintro f v j ⟨k,x,b⟩ _ live ⟨ok,data⟩
  by_cases h : x ≤ b
  · simp [RowMap.Holds, RowMap.step, visit, keys, Rows.words, bindRow, convert,
      live, ok, data, h, BitVec.not_lt.mpr h, flag]
  · simp [RowMap.Holds, RowMap.step, visit, keys, Rows.words, bindRow, convert,
      live, data, h, BitVec.not_le.mp h, flag]

private def offerResult (r : List Word × Word) := if r.2 != 0 then some r.1 else none

private theorem reports (xs : List Word) :
    offerResult (if xs.length % 3 = 0 then RowMap.result convert (Rows.triples xs) else ([],0))
      = report xs := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | k :: x :: b :: rest =>
    have aligned : (k :: x :: b :: rest).length % 3 = rest.length % 3 := by
      simp only [List.length_cons]
      omega
    rw [report, ← reports rest, aligned]
    by_cases good : x ≤ b
    · by_cases fits : rest.length % 3 = 0
      · simp [Rows.triples, RowMap.result, convert, good, fits, offerResult, apply_ite]
      · simp [fits, good, offerResult]
    · simp [Rows.triples, RowMap.result, convert, good, offerResult]
termination_by structural xs

theorem report_offer (e : Plugin.Entry) (h : e.provider = consumer) (rows : List Word)
    (small : rows.length < 2^32) : e.offer [rows] [] = report rows := by
  have parsed := consumer_eq.2.2.trans body
  have run := RowMap.run consumer parsed consumer_eq.1 consumer_eq.2.1 rows small
    (Rows.triples rows) (Rows.triples_pack rows) (by decide) (by decide)
    (fun _ => rfl) (by decide) (by decide) (one [rows])
  unfold Plugin.Entry.offer
  rw [h,run]
  exact reports rows

end Lorenz.Library.Allowance.Records
