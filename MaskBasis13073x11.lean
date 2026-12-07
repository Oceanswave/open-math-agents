import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1527784,1066095,1041008,603871,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x1,0x1e,0x56,0x6c,0x36,0x6a,0x78]),
(11,#[0x7ff,0x21b,0x1c5,0x22b,0x3b,0x233,0x4c5,0x5c1,0x545,0x239,0x585]),
(13,#[0x1fff,0x124,0x418,0x844,0x1c0,0x1402,0x1210,0x212,0x100a,0xe0,0x884,0x608,0x920]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x3b8ac,0xecf8,0x2e6c6,0x5fca,0x78758,0x4da96,0x3cd26,0x5526e,0x429de,0x7b942,0x764aa,0x64b3c,0x695b2,0x1ae1e,0x53fa0,0x63674,0x1f370,0x351dc]),
(23,#[0x1,0x55c2e6,0x2676b4,0x7cc15c,0x1c6d3a,0x641de6,0x2bb1f0,0x1b78cc,0x53a56c,0x5e5b42,0x797416,0x51fb90,0x9df8a,0x682e9e,0x42da7a,0x36a5ca,0x331ed8,0xf8dd4,0x67b826,0x5cb638,0x3a833e,0x2d6e64,0x6743aa]),
(29,#[0x1,0x4382136,0x4812f14,0x1110946c,0x4d70118,0x2146da0,0x9181c52,0x190241d4,0x8389e8,0x405c2c6,0x14714c80,0x1e428842,0x3581b04,0x158ab080,0x1a095130,0x322a416,0x43546a,0x83606b0,0x1084509e,0x4ca38a,0x18d0e808,0x5e47040,0xae09026,0x128e0624,0x16d8a10,0x6203ac8,0xd8a4222,0xa3d2048,0x1b210708]),
(31,#[0x7fffffff,0x654c49a7,0x386364b5,0x17a18c5d,0x1e906d1b,0x1f220775,0x427a9953,0x4b06e2b5,0x16f98345,0x404776c7,0x2bf1d19,0x57d19a81,0x61493b8d,0x7c0e28ad,0x748e4539,0x495db443,0x422dba93,0x1ca2712f,0x3514703f,0x31dc9287,0x1598beb,0x18b8fd41,0x636ee203,0x22c19f69,0x2d4760d3,0x4a995e43,0x2ee044f9,0x58b60979,0x3a3185e9,0x2d26c61d,0x659232a7])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-632) (-569)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-568) (-505)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-504) (-441)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-440) (-377)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-376) (-313)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-312) (-249)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-248) (-185)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis (-184) (-121)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis (-120) (-57)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis (-56) 7=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 8 71=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 72 135=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 136 199=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 200 263=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13073 basis 264 327=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13073 basis 328 391=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13073 basis 392 455=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13073 basis 456 519=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13073 basis 520 583=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 13073 basis 584 617=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x11 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 1449293174609=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-632)) (u:=617) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-569)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-505)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-441)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-377)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-313)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-249)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-185)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-121)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-57)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤7
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤71
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤135
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤199
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤263
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤327
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤391
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤455
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤519
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤583
  · exact zone_clear z18 (by omega) h18
  exact zone_clear z19 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
