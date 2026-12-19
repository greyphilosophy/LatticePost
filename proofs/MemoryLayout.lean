import RecoveryLayout

-- Generated from C offsets and WP validity goals by verification/memory_layout.py.
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode)

structure Span where
  cell : Nat
  count : Nat
  offset : Nat
  stride : Nat

inductive Member
  | key_left | key_pk | key_tr | key_root | key_a | key_s1 | key_s2 | key_t0
  | work_prefix | work_hash | work_lo | work_random | work_stream | work_sig | work_offsets | work_visits | work_z | work_r | work_v | work_y | work_w | work_c | work_tmp
  deriving DecidableEq

def isKey : Member → Bool
  | .key_left | .key_pk | .key_tr | .key_root | .key_a | .key_s1 | .key_s2 | .key_t0 => true
  | _ => false

def keyCells : Mode → Nat
  | .small => 8801
  | .large => 14305

def keyBytes : Mode → Nat
  | .small => 31080
  | .large => 51176

def workCells : Mode → Nat
  | .small => 16724
  | .large => 21483

def workBytes : Mode → Nat
  | .small => 39776
  | .large => 52216

def member : Mode → Member → Span
  | .small, .key_left => ⟨0, 1, 0, 8⟩
  | .small, .key_pk => ⟨1, 1312, 8, 1⟩
  | .small, .key_tr => ⟨1313, 64, 1320, 1⟩
  | .small, .key_root => ⟨1377, 256, 1384, 4⟩
  | .small, .key_a => ⟨1633, 4096, 2408, 4⟩
  | .small, .key_s1 => ⟨5729, 1024, 18792, 4⟩
  | .small, .key_s2 => ⟨6753, 1024, 22888, 4⟩
  | .small, .key_t0 => ⟨7777, 1024, 26984, 4⟩
  | .small, .work_prefix => ⟨0, 1257, 0, 1⟩
  | .small, .work_hash => ⟨1257, 832, 1257, 1⟩
  | .small, .work_lo => ⟨2089, 1024, 2092, 4⟩
  | .small, .work_random => ⟨3113, 4276, 6188, 1⟩
  | .small, .work_stream => ⟨7389, 256, 10464, 1⟩
  | .small, .work_sig => ⟨7645, 2420, 10720, 1⟩
  | .small, .work_offsets => ⟨10065, 1024, 13140, 4⟩
  | .small, .work_visits => ⟨11089, 3, 17236, 4⟩
  | .small, .work_z => ⟨11092, 1024, 17248, 4⟩
  | .small, .work_r => ⟨12116, 1024, 21344, 4⟩
  | .small, .work_v => ⟨13140, 1024, 25440, 4⟩
  | .small, .work_y => ⟨14164, 1024, 29536, 4⟩
  | .small, .work_w => ⟨15188, 1024, 33632, 4⟩
  | .small, .work_c => ⟨16212, 256, 37728, 4⟩
  | .small, .work_tmp => ⟨16468, 256, 38752, 4⟩
  | .large, .key_left => ⟨0, 1, 0, 8⟩
  | .large, .key_pk => ⟨1, 1952, 8, 1⟩
  | .large, .key_tr => ⟨1953, 64, 1960, 1⟩
  | .large, .key_root => ⟨2017, 256, 2024, 4⟩
  | .large, .key_a => ⟨2273, 7680, 3048, 4⟩
  | .large, .key_s1 => ⟨9953, 1280, 33768, 4⟩
  | .large, .key_s2 => ⟨11233, 1536, 38888, 4⟩
  | .large, .key_t0 => ⟨12769, 1536, 45032, 4⟩
  | .large, .work_prefix => ⟨0, 1543, 0, 1⟩
  | .large, .work_hash => ⟨1543, 832, 1543, 1⟩
  | .large, .work_lo => ⟨2375, 1280, 2376, 4⟩
  | .large, .work_random => ⟨3655, 5300, 7496, 1⟩
  | .large, .work_stream => ⟨8955, 256, 12796, 1⟩
  | .large, .work_sig => ⟨9211, 3309, 13052, 1⟩
  | .large, .work_offsets => ⟨12520, 1280, 16364, 4⟩
  | .large, .work_visits => ⟨13800, 3, 21484, 4⟩
  | .large, .work_z => ⟨13803, 1280, 21496, 4⟩
  | .large, .work_r => ⟨15083, 1536, 26616, 4⟩
  | .large, .work_v => ⟨16619, 1536, 32760, 4⟩
  | .large, .work_y => ⟨18155, 1280, 38904, 4⟩
  | .large, .work_w => ⟨19435, 1536, 44024, 4⟩
  | .large, .work_c => ⟨20971, 256, 50168, 4⟩
  | .large, .work_tmp => ⟨21227, 256, 51192, 4⟩

end LatticePost.Reference.CSource.Typed
