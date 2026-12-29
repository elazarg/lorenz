use "exact.vlib";

// Hold one slot for the batch. Calls stop costing quota after the ninth,
// while the loop keeps paying for the attempts.
pool steps 24584 cells 4 frames 1 spends (Calls = 9, Slots = 0)
  with (quota(Calls) calls = 9, quota(Slots) slots = 1) {
  if split slots 1 as lease {
    repeat 4096 { call process(calls); }
    merge lease into slots;
  } else {}
}
