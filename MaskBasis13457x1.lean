import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3359599,338425,682382,426711,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x7f,0x52,0x26,0x38,0x1c,0x64,0x4a]),
(11,#[0x7ff,0x19a,0x16c,0x60e,0x472,0x2b4,0x2d4,0x4e2,0x706,0x368,0x598]),
(13,#[0x1,0x28c,0x72,0x342,0x1504,0x644,0x102c,0xd02,0x898,0x82a,0x10b0,0x1380,0xc50]),
(17,#[0x1ffff,0x1b0df,0xf3d5,0x5a7f,0x17b93,0xf6ab,0x1df7,0x1cdd9,0x1cba7,0x1974f,0x6ecf,0x1bee1,0x155bd,0x1277b,0x1f969,0xaf3d,0x1ec37]),
(19,#[0x1,0x73839,0x2a5e9,0x3f603,0x1dcc3,0x2c35b,0x4aaa7,0x39327,0x7a2f,0x22d9b,0x59b45,0x745e1,0x64c9d,0x65553,0x5ac35,0x433b9,0x406fd,0x17a55,0x1c1cf]),
(23,#[0x7fffff,0x799d08,0x7b82c2,0x526e86,0x2eda84,0x6eb58,0x76483c,0x35a706,0x4ce8b2,0x3944f8,0x4539e8,0xeb456,0x6a2d70,0x179ca2,0x1f229c,0x4d1732,0x60e5ac,0x3c126e,0x1ad760,0x215b74,0x61764a,0x4341de,0x10b99e]),
(29,#[0x1,0xc21b818,0x7c0214a,0x9916b0,0x4ab9044,0x45ec084,0x1164f08,0x162c8114,0x182323a,0x18289886,0x1080cab2,0x1a1180b4,0x105d08e0,0x9a81c28,0x8a12392,0x12712144,0x50e0564,0x1c42e82,0xb406216,0x1354c042,0x18464506,0x17131060,0xa204d1a,0x43c9a20,0x840de88,0x8827548,0x35a2640,0x14a100f8,0x607610c]),
(31,#[0x7fffffff,0x2822c7d7,0x5895591d,0x4b3c584b,0x33c18373,0x40b87f31,0x31ca1ae5,0x168659ab,0x4a0fb507,0x348c2e2f,0x35558f81,0x4446ee53,0xb46f499,0x2f212e71,0x1369c46d,0x7d0099a7,0x659900bf,0x362396c9,0xe7484f5,0x192f62d1,0x4a776223,0x1f1aaad,0x7474312d,0x60adf053,0x559a6169,0x2758538d,0xcfe1d03,0x4ec183cd,0x521a3cd3,0x389aa91b,0x6be34415])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13457 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13457 basis (-184) (-121)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13457 basis (-120) (-57)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13457 basis (-56) 7=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13457 basis 8 71=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13457 basis 72 135=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13457 basis 136 199=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13457 basis 200 263=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13457 basis 264 327=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13457 basis 328 371=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13457x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13457 1561070 270009597168=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-184)) (u:=371) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-121)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-57)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤7
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤71
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤135
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤199
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤263
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤327
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
