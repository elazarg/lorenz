# What Lorenz can use from Blood

[Blood](https://github.com/anomalyco/blood) is a useful comparison because
its [language examples](https://blood-lang.org/) put service selection,
refined inputs and testing in the same workflow. An effect declaration
identifies a needed service. A provider can supply a fixed clock or a
failing file system in a test. Lorenz can already replace a procedure and
recheck the caller. Here the corresponding experiment is to **replace a
compiler decision** and ask the same checker about the resulting bytes.

I inspected three parts of the compiler at revision
`41feb30de94845fcb265d7a0213b8c5df1f93070`.

| Blood source | Relevant decision for Lorenz | Falsification test |
| --- | --- | --- |
| [BIR instruction verification](https://github.com/anomalyco/blood/blob/41feb30de94845fcb265d7a0213b8c5df1f93070/compiler/prove/domain/check.blood) connects facts to bounds, casts and wrapping arithmetic. | Keep word width, literal values, signedness and proof conditions visible up to instruction selection. | Try a shift by 32 and a zero divisor. A wrapping or trapping target operation needs a proof or a guard. |
| [BIR rewrite validation](https://github.com/anomalyco/blood/blob/41feb30de94845fcb265d7a0213b8c5df1f93070/compiler/emit/check_bir_rewrite.blood) checks witnesses and correspondence of contracts, blocks and ownership across specific optimizations. | State the observation relation once. Require evidence of that relation for each candidate, even when two plans deliver the same final arrays. | Change a charged refusal or an unused grant while keeping every final word. |
| [Native frame checking](https://github.com/anomalyco/blood/blob/41feb30de94845fcb265d7a0213b8c5df1f93070/compiler/asm/native/check_frame.blood) checks stack slots with an independent liveness computation. | Compute resource bounds on the decoded module and test them with a separate interpreter. An optimizer's estimate cannot authorize execution. | Reduce an operand or control limit by one, swap an eager select for a conditional or change a local index. |

These are readings of specific passes. Blood describes itself as pre-alpha
and documents [ownership limitations](https://github.com/anomalyco/blood/blob/dev/.github/SECURITY.md).
The comparison supplies design ideas and negative tests. Lorenz's guarantees
need their own proofs. In particular Lorenz has to account for the resources
of a **refused** operation, a subsequent retry and the final settlement.
An ordinary value equality alone cannot discharge that obligation.
