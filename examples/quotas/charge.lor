// Pay for a write only when both requests succeed.
proc charge(quota(Fuel) q, array out, word amount) {
  if split q amount as fee {
    reserve out amount upto 1 {
      fill out q.balance;
      spend fee;
    } else {
      merge fee into q;
    }
  } else {}
}

pool steps 59 cells 3 frames 1 spends (Fuel = 0..3)
  with (quota(Fuel) q = 3) {
  array out;
  repeat 5 { call charge(q, out, 1); }
  drop out;
}
