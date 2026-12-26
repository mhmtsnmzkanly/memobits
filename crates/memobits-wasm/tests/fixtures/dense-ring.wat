(module
  (import "host" "alloc" (func $alloc (param i32) (result i32)))
  (import "host" "extend" (func $extend (param i32 i32 i32) (result i32)))
  (import "host" "free" (func $free (param i32 i32)))
  (import "host" "drop" (func $drop (param i32)))
  ;; One private ring descriptor per instance. Width is fixed at initialization.
  (global $initialized (mut i32) (i32.const 0))
  (global $base (mut i32) (i32.const 0))
  (global $cap (mut i32) (i32.const 0))
  (global $head (mut i32) (i32.const 0))
  (global $len (mut i32) (i32.const 0))
  (global $width (mut i32) (i32.const 4))
  (global $owned (mut i32) (i32.const 0))
  (memory (export "memory") 1)
  (func (export "init") (param $owned_flag i32)
    ;; A ring has one immutable element layout for its entire lifetime.
    (if (global.get $initialized) (then (unreachable)))
    (global.set $initialized (i32.const 1))
    (global.set $owned (local.get $owned_flag))
    (global.set $width (if (result i32) (local.get $owned_flag)
      (then (i32.const 8)) (else (i32.const 4)))))
  (func (export "len") (result i32) (global.get $len))
  (func (export "capacity") (result i32) (global.get $cap))
  (func $address (param $index i32) (result i32)
    ;; Widen the addition to avoid wraparound for large capacities.
    (i32.add (global.get $base)
      (i32.mul (i32.wrap_i64
        (i64.rem_u
          (i64.add (i64.extend_i32_u (global.get $head)) (i64.extend_i32_u (local.get $index)))
          (i64.extend_i32_u (global.get $cap)))) (global.get $width))))
  (func $reserve (export "reserve") (param $required i32) (result i32)
    (local $new i32) (local $i i32)
    (if (i32.eqz (global.get $initialized)) (then (unreachable)))
    (if (i32.le_u (local.get $required) (global.get $cap)) (then (return (i32.const 1))))
    ;; The host allocator uses a bounded memory arena. Reject byte overflow first.
    (if (i32.gt_u (local.get $required) (i32.div_u (i32.const 65535) (global.get $width)))
      (then (return (i32.const 0))))
    ;; Extending a wrapped ring changes its modulus and would invalidate its
    ;; second span. Relocate that case. An unwrapped ring can grow in place.
    (if (i32.and (i32.ne (global.get $base) (i32.const 0))
          (i64.le_u
            (i64.add (i64.extend_i32_u (global.get $head)) (i64.extend_i32_u (global.get $len)))
            (i64.extend_i32_u (global.get $cap))))
      (then
        (if (call $extend (global.get $base)
              (i32.mul (global.get $cap) (global.get $width))
              (i32.mul (local.get $required) (global.get $width)))
          (then (global.set $cap (local.get $required)) (return (i32.const 1)))) ))
    (local.set $new (call $alloc (i32.mul (local.get $required) (global.get $width))))
    (if (i32.eqz (local.get $new)) (then (return (i32.const 0))))
    (block $done (loop $copy
      (br_if $done (i32.ge_u (local.get $i) (global.get $len)))
      (memory.copy
        (i32.add (local.get $new) (i32.mul (local.get $i) (global.get $width)))
        (call $address (local.get $i)) (global.get $width))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $copy)))
    ;; Ownership transfers to the new allocation. Old bytes are stale.
    (if (global.get $base) (then
      (call $free (global.get $base) (i32.mul (global.get $cap) (global.get $width)))))
    (global.set $base (local.get $new))
    (global.set $cap (local.get $required))
    (global.set $head (i32.const 0))
    (i32.const 1))
  (func (export "push") (param $a i32) (param $b i32) (result i32)
    (local $p i32)
    (if (i32.eqz (global.get $initialized)) (then (unreachable)))
    (if (i32.eq (global.get $len) (global.get $cap)) (then (return (i32.const 0))))
    (local.set $p (call $address (global.get $len)))
    (i32.store (local.get $p) (local.get $a))
    (if (global.get $owned) (then (i32.store offset=4 (local.get $p) (local.get $b))))
    (global.set $len (i32.add (global.get $len) (i32.const 1)))
    (i32.const 1))
  (func (export "pop") (result i32 i32 i32)
    (local $p i32) (local $a i32) (local $b i32)
    (if (i32.eqz (global.get $initialized)) (then (unreachable)))
    (if (i32.eqz (global.get $len)) (then
      (return (i32.const 0) (i32.const 0) (i32.const 0))))
    (local.set $p (call $address (i32.const 0)))
    (local.set $a (i32.load (local.get $p)))
    (if (global.get $owned) (then (local.set $b (i32.load offset=4 (local.get $p)))))
    (global.set $head (if (result i32) (i32.eq (i32.add (global.get $head) (i32.const 1)) (global.get $cap))
      (then (i32.const 0)) (else (i32.add (global.get $head) (i32.const 1)))))
    (global.set $len (i32.sub (global.get $len) (i32.const 1)))
    (local.get $a) (local.get $b) (i32.const 1))
  (func (export "clear")
    (local $i i32)
    (if (i32.eqz (global.get $initialized)) (then (unreachable)))
    ;; Cleanup visits exactly the live range, including both wrapped spans.
    (if (global.get $owned) (then
      (block $done (loop $visit
        (br_if $done (i32.ge_u (local.get $i) (global.get $len)))
        (call $drop (i32.load (call $address (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $visit)))))
    (global.set $len (i32.const 0))
    (global.set $head (i32.const 0))
    (if (global.get $base) (then
      (call $free (global.get $base) (i32.mul (global.get $cap) (global.get $width)))))
    (global.set $base (i32.const 0))
    (global.set $cap (i32.const 0)))
)
