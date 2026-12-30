(module
  (memory (export "memory") 1)
  (global (export "payload") i32 (i32.const 0))
  (func (export "run") (param i32) (result i32)
    block
      local.get 0
      i32.const 7
      i32.ne
      br_if 0
      loop
        br 0
      end
    end
    i32.const 5))
