use "stock.vlib";
use "../quotas/worker.vlib";

pool steps 120 cells 25 frames 1 delivers ([17,17]) spends (Boards = 2, Chips = 4, Calls = 2)
  with (quota(Boards) boards = 3, quota(Chips) chips = 5, quota(Calls) calls = 4) {
  array out;
  repeat 2 { push out 0; }
  repeat 2 { trim out; }
  call inventory(boards, chips) as (stock);
  call start(calls, out) as (job);
  repeat 4 {
    call assemble(stock);
    match stock {
      left {
        resume(job, 17);
        match job { left {} right {} }
      }
      right {}
    }
  }
  cancel(job) as (calls, out);
  call count(stock) as (boards, chips);
  drop out;
}
