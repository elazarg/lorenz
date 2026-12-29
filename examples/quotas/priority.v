// Take a free pass when available. Otherwise pay two credits.
pool steps 24004 cells 4 frames 0 spends (Passes = 1200, Credits = 3600)
  with (quota(Passes) free = 1200, quota(Credits) paid = 5000) {
  repeat 3000 {
    if split free 1 as pass {
      spend pass;
    } else {
      if split paid 2 as fee { spend fee; } else {}
    }
  }
}
