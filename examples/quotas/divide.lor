// Return the choice itself so that the caller owns both outcomes.
proc divide(quota(Calls) q) returns (((quota(Calls), quota(Calls)) | quota(Calls)) q)
  ensures q.left when q.balance >= 2
  ensures q.right when q.balance <= 1
  ensures q.left.first.balance == q.balance - 2
  ensures q.left.second.balance == 2
  ensures q.right.balance == q.balance {
  split q 2;
}

pool steps 26 cells 6 frames 1 delivers ([10,3]) spends (Calls = 1, Bytes = 0)
  with (quota(Calls) q = 4, quota(Bytes) b = 10) {
  array receipt;
  call divide(q);
  match q {
    left {
      unpack q as q child;
      if split child 1 as cost {
        spend cost;
      } else {}
      merge child into q;
    }
    right {}
  }
  // Twelve bytes would be needed. The failed split retains all ten.
  if split b (q.balance * 4) as tooBig {
    spend tooBig;
  } else {
    push receipt b.balance;
  }
  push receipt q.balance;
  drop receipt;
}
