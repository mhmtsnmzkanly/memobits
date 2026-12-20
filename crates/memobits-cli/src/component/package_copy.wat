;; Instantiate this template once in each direction. The source descriptor
;; stays in its original module. Only the bytes cross the memory boundary.
(func $copy_FROM (param $src i32) (param $dst i32)
  (local $p i32) (local $n i32) (local $block i32) (local $new i32)
  (local $i i32) (local $byte i32) (local $needed i32)
  (local $min i32) (local $max i32)
  local.get $src i32.const 12 call $range_FROM
  local.get $dst i32.const 12 call $range_TO
  local.get $src i32.load $FROM local.set $p
  local.get $src i32.load $FROM offset=4 local.set $n
  local.get $src i32.load $FROM offset=8 local.tee $block
  if
    local.get $block i32.const -9 i32.gt_u if unreachable end
    local.get $block i32.const 3 i32.and if unreachable end
    local.get $block i32.const 8 i32.add local.get $p i32.ne if unreachable end
    local.get $block i32.load $FROM local.get $n i32.lt_u if unreachable end
  end
  local.get $p local.get $n call $range_FROM

  ;; Validate UTF-8 before allocating. Bound the first continuation byte
  ;; to reject overlong encodings, surrogates and scalars above U+10FFFF.
  block $end
    loop $next
      local.get $i local.get $n i32.eq br_if $end
      local.get $p local.get $i i32.add i32.load8_u $FROM local.set $byte
      local.get $i i32.const 1 i32.add local.set $i
      local.get $needed
      if
        local.get $byte local.get $min i32.lt_u if unreachable end
        local.get $byte local.get $max i32.gt_u if unreachable end
        i32.const 128 local.set $min
        i32.const 191 local.set $max
        local.get $needed i32.const 1 i32.sub local.set $needed
        br $next
      end
      local.get $byte i32.const 128 i32.lt_u br_if $next
      local.get $byte i32.const 194 i32.lt_u if unreachable end
      local.get $byte i32.const 244 i32.gt_u if unreachable end
      i32.const 128 local.set $min
      i32.const 191 local.set $max
      i32.const 1 local.set $needed
      local.get $byte i32.const 224 i32.lt_u br_if $next
      i32.const 2 local.set $needed
      local.get $byte i32.const 224 i32.eq if i32.const 160 local.set $min end
      local.get $byte i32.const 237 i32.eq if i32.const 159 local.set $max end
      local.get $byte i32.const 240 i32.lt_u br_if $next
      i32.const 3 local.set $needed
      local.get $byte i32.const 240 i32.eq if i32.const 144 local.set $min end
      local.get $byte i32.const 244 i32.eq if i32.const 143 local.set $max end
      br $next
    end
  end
  local.get $needed if unreachable end

  local.get $n call $reserve_TO local.tee $new i32.eqz if unreachable end
  local.get $new i32.const -9 i32.gt_u if unreachable end
  local.get $new i32.const 8 i32.add local.get $n call $range_TO
  local.get $new i32.const 8 i32.add local.get $p local.get $n memory.copy $TO $FROM
  local.get $dst local.get $new i32.const 8 i32.add i32.store $TO
  local.get $dst local.get $n i32.store $TO offset=4
  local.get $dst local.get $new i32.store $TO offset=8
  local.get $block if local.get $block call $release_FROM end)
