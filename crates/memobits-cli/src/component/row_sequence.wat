;; Mode 0 consumes a canonical input, 1 consumes a guest result, 2 drops
;; the lifted result after the caller has finished reading it.
(local $n i32) (local $from i32) (local $to i32) (local $h i32)
(local $in i32) (local $out i32) (local $bytes i32)
(local.set $n (i32.load offset=4 (local.get $src)))
(local.set $from (i32.load (local.get $src)))
(local.set $in (select (i32.const GUEST) (i32.const CANON) (i32.eq (local.get $mode) (i32.const 1))))
(local.set $out (select (i32.const CANON) (i32.const GUEST) (local.get $mode)))
(if (i32.gt_u (local.get $n) (i32.div_u (i32.const -1) (local.get $out))) (then unreachable))
(local.set $bytes (i32.mul (local.get $n) (local.get $out)))
(if (i32.ne (local.get $mode) (i32.const 2)) (then
  (if (local.get $mode) (then (local.set $to (call $alloc (local.get $bytes))))
    (else
      (if (local.get $bytes) (then
        (local.set $h (call $block (local.get $bytes)))
        (local.set $to (i32.add (local.get $h) (i32.const 8)))))
      (i32.store offset=8 (local.get $dst) (local.get $h))))
  (i32.store (local.get $dst) (local.get $to))
  (i32.store offset=4 (local.get $dst) (local.get $n))))
VISIT
(if (i32.eq (local.get $mode) (i32.const 1)) (then
    (local.set $h (i32.load offset=8 (local.get $src)))
    (if (local.get $h) (then (call $release (local.get $h)))))
  (else (if (i32.load offset=4 (local.get $src)) (then (call $free (i32.load (local.get $src)))))))
