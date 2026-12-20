;; Storage capacity is measured in bytes. The descriptor holds an element count.
local.get $a i32.load $FROM local.set $p
local.get $a i32.load $FROM offset=4 local.set $len
local.get $a i32.load $FROM offset=8 local.set $old
local.get $len i64.extend_i32_u i64.const STRIDE i64.mul
i64.const 4294967295 i64.gt_u if unreachable end
local.get $len i32.const STRIDE i32.mul local.set $bytes
local.get $old
if
  local.get $old i32.const -9 i32.gt_u if unreachable end
  local.get $old i32.const 3 i32.and if unreachable end
  local.get $old i32.const 8 i32.add local.get $p i32.ne if unreachable end
  local.get $old i32.load $FROM local.get $bytes i32.lt_u if unreachable end
  local.get $p local.get $bytes call $range_FROM
else
  local.get $bytes if unreachable end
end
local.get $bytes
if
  local.get $bytes call $reserve_TO local.tee $new i32.eqz if unreachable end
  local.get $new i32.const -9 i32.gt_u if unreachable end
  local.get $new i32.const 8 i32.add local.set $q
  local.get $q local.get $bytes call $range_TO
  TRANSFER
end
local.get $b local.get $q i32.store $TO
local.get $b local.get $len i32.store $TO offset=4
local.get $b local.get $new i32.store $TO offset=8
local.get $old if local.get $old call $release_FROM end
