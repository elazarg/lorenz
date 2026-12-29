use "process.vlib";

pool steps 11 cells 3 frames 1 spends (Calls = 1)
  with (quota(Calls) budget = 5) {
  if split budget 2 as allowance {
    call process(allowance);
    merge allowance into budget;
  } else {}
}
