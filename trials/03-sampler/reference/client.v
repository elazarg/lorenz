use "provider.vlib";

pool steps 109 cells 42 frames 1 spends (Ticks = 2, Energy = 4)
  with (quota(Ticks) ticks = 5, quota(Energy) energy = 9) {
  array log;
  push log 97;
  if split ticks 3 as window {
    if split energy 5 as supply {
      call connect(window, supply, log) as (rec);
      resume(rec, 11, 29);
      match rec { left {} right {} }
      resume(rec, 31, 13);
      match rec { left {} right {} }
      resume(rec, 41, 43);
      match rec { left {} right {} }
      cancel(rec) as (window, supply, log);
      merge supply into energy;
    } else {}
    merge window into ticks;
  } else {}
  push log ticks.balance;
  push log energy.balance;
  drop log;
}
