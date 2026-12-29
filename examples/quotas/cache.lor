// Read a saved entry for two credits, or pay for a call on a miss.
pool steps 20491 cells 7 frames 0 delivers ([]) spends (Calls = 2047, Reads = 2)
  with (quota(Calls) c = 4000, quota(Reads) r = 5) {
  array cache;
  push cache 7;
  repeat 2048 {
    if pop value = cache {
      if split r 2 as cost { spend cost; } else {}
    } else {
      if split c 1 as fee { spend fee; } else {}
    }
  }
  drop cache;
}
