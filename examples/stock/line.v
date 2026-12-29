use "stock.vlib";

pool steps 78 cells 21 frames 1 delivers ([1,1,0,0,1,1]) spends (Boards = 2, Chips = 4)
  with (quota(Boards) boards = 3, quota(Chips) chips = 5) {
  array record;
  call inventory(boards, chips) as (stock);
  repeat 4 {
    call assemble(stock);
    match stock {
      left { push record 1; }
      right { push record 0; }
    }
  }
  call count(stock) as (boards, chips);
  push record boards.balance;
  push record chips.balance;
  drop record;
}
