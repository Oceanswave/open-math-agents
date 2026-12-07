import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2587737,1121081,768381,190172,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0xc,0x12,0x12,0xc]),
(7,#[0x7f,0x43,0x25,0x19,0x19,0x25,0x43]),
(11,#[0x1,0x44f,0x257,0x3c9,0x197,0x571,0xeb,0x699,0x13d,0x6a5,0x723]),
(13,#[0x1fff,0x19cf,0x1a5f,0xfe9,0x1b75,0x73f,0x16eb,0x15db,0x1f39,0xbb7,0x5fd,0x1e97,0x1ce7]),
(17,#[0x1ffff,0x17685,0xca9b,0x6575,0x6967,0x15e07,0x11f19,0x1f445,0x11e35,0xb1e3,0x88bf,0x63e3,0x181eb,0x19a59,0xba99,0x1654d,0x85bb]),
(19,#[0x7ffff,0x2d986,0x1ca3c,0x260fc,0x42f58,0x7262c,0xd7d0,0x44daa,0x711ca,0x4b256,0x6a4d2,0x5388e,0x55b22,0xbeb0,0x3464e,0x1af42,0x3f064,0x3c538,0x619b4]),
(23,#[0x7fffff,0x47d93,0x51612f,0x29358b,0x23067d,0x3a5233,0x19c24f,0x408deb,0x1c1f51,0x232a8f,0xe8d27,0x2f4961,0x692f5,0x64b171,0x7154c5,0xaf839,0x57b103,0x724399,0x4c4a5d,0x3e60c5,0x51ac95,0x74868b,0x49be21]),
(29,#[0x1,0xbf6d5bd,0x133bedf3,0x3e3fbe7,0x1c797f2f,0x1abebe5d,0x156ff43f,0x1db5de4f,0x1fd5ae5d,0x96fedf9,0xf763bf3,0x15fbe69b,0x1d98a7ff,0x16e65fdd,0x1bde38df,0x1ec71ef7,0xefe99db,0x1ff9466f,0x1659f7eb,0x13f71bbd,0x7edfda5,0xe9d6aff,0x1c9eeb6f,0x1f0bfdab,0xe9f5f57,0x1d3fa78f,0x19f7f1f1,0x13edf733,0xf6adbf5]),
(31,#[0x1,0x5c693693,0x27b46987,0x5c6b113b,0x1c6bca35,0x241f587d,0x23a12dcf,0x79cc078b,0x52e42d9b,0x155b923b,0x196017fb,0x22bee9c1,0xc5bd857,0x73e464c3,0x2a97e0e5,0x26979a65,0x2659e965,0x2707e955,0x432627cf,0x6a1bda31,0x3977d45,0x5fe80699,0x5c49daa9,0x59b4274b,0x51e0339f,0x73b485c5,0x3e1af825,0x2c53d639,0x5c88d63b,0x61962de5,0x496c963b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13009 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13009 basis (-675) (-612)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13009 basis (-611) (-548)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13009 basis (-547) (-484)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13009 basis (-483) (-420)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13009 basis (-419) (-356)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13009 basis (-355) (-292)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13009 basis (-291) (-228)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13009 basis (-227) (-164)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13009 basis (-163) (-100)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13009 basis (-99) (-36)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13009 basis (-35) 28=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13009 basis 29 92=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13009 basis 93 156=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13009 basis 157 220=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13009 basis 221 284=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13009 basis 285 348=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13009 basis 349 412=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13009 basis 413 462=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13009x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13009 1483767 761805424239=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-675)) (u:=462) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-612)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-548)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-484)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-420)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-356)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-292)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-228)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-164)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-100)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-36)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤28
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤92
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤156
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤220
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤284
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤348
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤412
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
