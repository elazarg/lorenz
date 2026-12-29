// Try to append 200 records. Every committed write costs four credits.
pool steps 2404 cells 603 frames 0 spends (Credits = 0..800)
  with (quota(Credits) c = 801) {
  array out;
  repeat 200 {
    if split c 4 as fee {
      reserve out 1 {
        fill out c.balance;
        spend fee;
      } else {
        merge fee into c;
      }
    } else {}
  }
  drop out;
}
