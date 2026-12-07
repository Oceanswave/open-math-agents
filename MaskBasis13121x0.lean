import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1800409,966632,975113,520692,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x18,0xa,0x14,0x6]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x1,0x783,0x2ad,0x52d,0x4d9,0xe7,0x671,0x1b3,0x34b,0x355,0x41f]),
(13,#[0x1,0x16fd,0x1df3,0x1777,0x1f8f,0x1fd5,0x1dbd,0xf6f,0xaff,0x1c7f,0x1bbb,0x13ef,0xfdb]),
(17,#[0x1ffff,0x12e9f,0xc37f,0x17679,0x13d57,0x1dc3b,0x9fcb,0xded5,0x193bd,0xf727,0xaded,0x14fe5,0x170ef,0x1aaf3,0x79bb,0x1fb0d,0x1e5d3]),
(19,#[0x7ffff,0x69d84,0x3c83a,0x368e4,0xaf4c,0x7560c,0xf698,0x47d22,0x518da,0x4e456,0x6a272,0x5b18a,0x44be2,0x196f0,0x306ae,0x32f50,0x2716c,0x5c13c,0x21b96]),
(23,#[0x7fffff,0x1e493a,0x43ad64,0x8df2a,0x711e98,0x33832e,0x5584e6,0x241df4,0x7e4342,0x48ae9a,0xf0ed4,0x296e4c,0x327694,0x2b70f0,0x597512,0x42c27e,0x2fb824,0x6721aa,0x74c1cc,0x19788e,0x54fb10,0x26b5c2,0x5c9278]),
(29,#[0x1fffffff,0x18cc4120,0x1a038680,0x1780a900,0xa34402a,0x13881908,0xceb0002,0x8438e40,0x12202cc4,0x5134c10,0x96b0240,0x52406c2,0x282a22c,0x203838c,0x254902a,0x15024a90,0xc707010,0xd115050,0x10d80928,0x9035a4,0x20cb228,0x8cd0112,0x9c7084,0x100035cc,0x4260472,0x15008b14,0x25407a,0x587016,0x1208cc6]),
(31,#[0x1,0x3b69262e,0xe9e2cd6,0x4e4aa75a,0x4f8d3bc,0xa2fdc2e,0x64bd31cc,0x60ba679a,0x5125efd0,0x5d1d7318,0x51d80cfe,0x2bef4a44,0x2d21daf2,0x47c0e5ec,0x3c15cbcc,0x449aea6e,0x76575922,0x33d3a83c,0x37a703e2,0x4f5b84b4,0x2252f7d4,0x7f301b8a,0x18ceb8ba,0xbf7a48a,0x59e65d06,0x338cbd26,0x743bf450,0x3dcb1f20,0x5ae55272,0x6b347970,0x746496dc])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13121 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13121 basis (-567) (-504)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13121 basis (-503) (-440)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13121 basis (-439) (-376)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13121 basis (-375) (-312)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13121 basis (-311) (-248)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13121 basis (-247) (-184)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13121 basis (-183) (-120)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13121 basis (-119) (-56)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13121 basis (-55) 8=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13121 basis 9 72=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13121 basis 73 136=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13121 basis 137 200=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13121 basis 201 264=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13121 basis 265 328=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13121 basis 329 392=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13121 basis 393 456=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13121 basis 457 520=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13121 basis 521 572=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13121x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 13121 1502970 1185003181165=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-567)) (u:=572) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-504)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-440)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-376)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-312)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-248)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-184)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-120)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-56)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤8
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤72
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤136
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤200
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤264
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤328
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤392
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤456
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤520
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
