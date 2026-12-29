use "record.vlib";

// The declared price and payment range hold for any conforming record.
pool steps 2405 cells 603 frames 1 spends (Credits = 0..800)
  with (quota(Credits) c = 801) {
  array out;
  call record(c, out);
  drop out;
}
