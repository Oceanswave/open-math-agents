import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2582527,1129067,543722,380881,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x18,0xa,0x14,0x6]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x635,0x791,0x173,0x3a9,0x64b,0x527,0x15d,0x4e9,0x9f,0x2c7]),
(13,#[0x1,0x12a,0x44c,0xa0c,0x10d0,0x1026,0x270,0x390,0x1902,0x2c2,0xc14,0xc88,0x1520]),
(17,#[0x1ffff,0x19536,0x1a59c,0xf8cc,0x1e358,0x117e8,0x7af0,0x14cae,0x1bb42,0x10b76,0x1d4ca,0x3d78,0x5fa2,0x6b1e,0xcc7c,0xe696,0x1b2a6]),
(19,#[0x1,0x53bd0,0x771a8,0x75526,0x3e6e0,0x3499e,0x3a636,0x69b52,0x4fe82,0x3ac78,0x1e35c,0x417f2,0x4ad96,0x6c65c,0x7992c,0x767c,0x64aae,0x158ee,0xbdca]),
(23,#[0x7fffff,0x698399,0x2dc3c1,0x721a17,0xdf2a1,0x56b849,0x6e0917,0x372629,0x4e6ab,0x127479,0x6238cb,0x289597,0x69a915,0x531c47,0x1e2e49,0x556721,0x1464ed,0x689077,0x121d6b,0x54fb1,0x68584f,0x3c3b5,0x19c197]),
(29,#[0x1,0x16e65fdd,0x19f7f1f1,0xf763bf3,0x1f0bfdab,0x1db5de4f,0x7edfda5,0x1c797f2f,0x1ff9466f,0xbf6d5bd,0x1bde38df,0x13edf733,0x15fbe69b,0xe9f5f57,0x1fd5ae5d,0xe9d6aff,0x1abebe5d,0x1659f7eb,0x133bedf3,0x1ec71ef7,0xf6adbf5,0x1d98a7ff,0x1d3fa78f,0x96fedf9,0x1c9eeb6f,0x156ff43f,0x13f71bbd,0x3e3fbe7,0xefe99db]),
(31,#[0x7fffffff,0x41e507da,0x2017f966,0x59a6169a,0x5d41163e,0x5c5ed230,0x2396c96c,0x53ac29c6,0x23b62556,0x58f816aa,0x73a427a8,0x633f874,0x584b9678,0x237729c4,0x264bd8b4,0x3cd9d830,0xc1b9b3c,0x2d1bd264,0x2394eec4,0x1e69d21a,0x2e1fcc60,0x15e425ce,0x55681f1a,0x6aa46dc4,0x639435ca,0x369369c4,0xc4b7a3a,0x7c6882ba,0x5968659a,0x669fe804,0x5be0a782])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12241 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12241 basis (-816) (-753)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12241 basis (-752) (-689)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12241 basis (-688) (-625)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12241 basis (-624) (-561)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12241 basis (-560) (-497)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12241 basis (-496) (-433)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12241 basis (-432) (-369)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12241 basis (-368) (-305)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12241 basis (-304) (-241)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12241 basis (-240) (-177)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12241 basis (-176) (-113)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12241 basis (-112) (-49)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12241 basis (-48) 15=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12241 basis 16 79=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12241 basis 80 143=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12241 basis 144 207=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12241 basis 208 271=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12241 basis 272 335=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 12241 basis 336 392=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12241x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12241 1354332 1021597579291=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-816)) (u:=392) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-753)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-689)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-625)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-561)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-497)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-433)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-369)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-305)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-241)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-177)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-113)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-49)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤15
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤79
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤143
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤207
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤271
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤335
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
