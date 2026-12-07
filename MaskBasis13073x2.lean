import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2367313,1248384,752993,361787,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x7,0x15,0xb,0x19]),
(7,#[0x7f,0x54,0x32,0x70,0xe,0x4c,0x2a]),
(11,#[0x1,0x2ea,0x4ce,0x6b8,0x25e,0x13e,0x7c8,0x7a4,0x1d6,0x732,0x574]),
(13,#[0x1fff,0x1500,0x888,0xc10,0x242,0x902,0x380,0x70,0x1024,0x1090,0x20c,0x444,0x2a]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x72d44,0x3b09a,0x56c62,0xe9e4,0x25f14,0x2368e,0x6f032,0x15e98,0x5cc1a,0x5833a,0x197a8,0x4c0f6,0x716c4,0x28fa4,0x27970,0x4636a,0x590dc,0x22b4e]),
(23,#[0x1,0x7cea0c,0x6ea0f8,0x5b4f50,0x28fdc8,0x6ca74a,0x779b20,0x676b44,0x59d0ea,0x1c5cb6,0x3db0cc,0x4174f6,0x6f2e82,0x330dbc,0x6d3a38,0x570b9a,0x22d6e6,0x4d9ee,0x52e536,0x13bf14,0xaf2da,0x1f0576,0x30573e]),
(29,#[0x1,0x145502a8,0x884ccc8,0xe388304,0x125250c2,0x3c1e048,0x2a52a12,0x3700760,0x1920d824,0x19930064,0x142a904a,0x70e1414,0x466218c,0x120904b6,0x3dbc00,0xf6f00,0x1b482412,0xc611988,0xa0a1c38,0x1482550a,0x9803266,0x906c126,0x1b803b0,0x12152950,0x481e0f0,0x10c29292,0x830471c,0x4ccc844,0x5502a8a]),
(31,#[0x7fffffff,0x5a385d89,0x33d94ac1,0x75682a27,0x1a4ef283,0x25099b97,0x2e662c95,0x3f58729,0x578c60ad,0x1e41855f,0x49674197,0x7c96c10d,0xcf86939,0x6a8c9d43,0x401fae63,0xf23546d,0x362ac4f1,0x4675f803,0x42b93157,0x1c961f31,0x3083693f,0x6982e693,0x7aa18279,0x350631eb,0x14e1afc1,0x29346675,0x69d990a5,0x414f7259,0x645416af,0x3529bcd,0x11ba1c5b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-740) (-677)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-676) (-613)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-612) (-549)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-548) (-485)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-484) (-421)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-420) (-357)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-356) (-293)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis (-292) (-229)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis (-228) (-165)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis (-164) (-101)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis (-100) (-37)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis (-36) 27=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 28 91=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 92 155=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13073 basis 156 219=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13073 basis 220 283=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13073 basis 284 347=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13073 basis 348 411=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13073 basis 412 446=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 1447051668112=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-740)) (u:=446) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-677)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-613)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-549)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-485)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-421)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-357)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-293)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-229)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-165)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-101)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-37)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤27
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤91
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤155
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤219
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤283
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤347
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤411
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
