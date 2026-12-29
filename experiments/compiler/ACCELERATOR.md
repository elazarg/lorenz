# What can a GPU budget mean?

The existing quota experiment covers additive transfers and launches.
Charging a quota cannot establish that a compiler used only four vector
registers. A shared allocation lives once per workgroup. A private
allocation can be needed by every active lane. Test them separately.

## Plan

* Stage the tile parameters with pure Lorenz functions, including a loop with
  an early exit. Hold the interpreter to a finite allowance separate from
  the runtime price. A stage without sufficient work or with a runtime
  dependency must fail. Check that the same helper and price result when
  the computed literal is written by hand.
* Map a checked Lorenz word operation over a one-dimensional launch. Require
  disjoint output indices, valid input indices, no 32-bit wraparound in
  address calculation and a bound on logical bytes read and written.
  Try exact group boundaries and partial groups. Count whole waves when
  a group is only partly filled.
* Use an offline AMDGPU backend. Compare variants of the same calculation.
  Read the emitted code object's actual resource declarations. Try to
  pass a limit by changing code generation with the source held fixed.
  Reject a changed kernel, ABI, resource record, architecture or budget.
* State the trust boundary of the device model. Separate proofs about
  logical invocations from assumptions about compiler reports, hardware
  allocations and launch conditions. A feasible allocation does not
  predict the scheduler or elapsed time.

The [AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html) distinguishes
per-workgroup fixed memory, per-work-item private storage, scalar and
vector registers, wave size and required launch shape. The experiment
must keep those units and scopes visible to the programmer.
