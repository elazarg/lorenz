use "worker.vlib";

pool steps 42 cells 9 frames 1 delivers ([99], [17,23]) spends (Calls = 2, Slots = 0)
  with (quota(Calls) calls = 5, quota(Slots) slots = 1) {
  array out;
  array cache;
  push cache 99;
  if split slots 1 as busy {
    if split calls 2 as allowance {
      call start(allowance, out) as (job);
      resume(job, 17);
      match job {
        left { drop cache; }
        right {
          drop cache;
          resume(job, 17);
          match job { left {} right {} }
        }
      }
      resume(job, 23);
      match job { left {} right {} }
      cancel(job) as (unused, out);
      merge unused into calls;
    } else { drop cache; }
    merge busy into slots;
  } else { drop cache; }
  drop out;
}
