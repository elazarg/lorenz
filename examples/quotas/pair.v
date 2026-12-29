use "pair.vlib";

pool steps 53 cells 16 frames 2 delivers ([17,23]) spends (Calls = 2)
  with (quota(Calls) credit = 2) {
  array log;
  repeat 2 { push log 0; }
  repeat 2 { trim log; }
  call start(credit, log) as (job);
  call sendPair(job, 17, 23);
  match job {
    left {}
    right { match job { left {} right {} } }
  }
  cancel(job) as (credit, log);
  drop log;
}
