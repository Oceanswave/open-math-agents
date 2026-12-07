import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2576018,789569,679726,612021,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x1,0x63,0x2d,0x1b,0x59,0x35,0x47]),
(11,#[0x7ff,0x2d2,0x18e,0x4aa,0x7c,0x326,0x64c,0x3e0,0x552,0x718,0x4b4]),
(13,#[0x1fff,0x1088,0x842,0x700,0x1204,0x304,0xa8,0x540,0x830,0x812,0x38,0x1084,0x442]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x73127,0x3a4b5,0x3a46b,0xed93,0x477d,0xbcc7,0x7d1a1,0x14b8f,0x4ae8b,0x51753,0x71d29,0x58bf,0x633d1,0x3ee21,0x49b71,0x5625d,0x2d25d,0x648cf]),
(23,#[0x7fffff,0x527954,0x63193a,0x1d7462,0x690f46,0x1f4782,0x12b62e,0x49c574,0x7d9214,0xde98c,0x17ea24,0x7b3068,0x160cde,0x2457e8,0x3197b0,0x2849be,0x2ea392,0x746d48,0x41e2f8,0x62f096,0x462eb8,0x5c98c6,0x2a9e4a]),
(29,#[0x1fffffff,0x10239109,0x901206b,0x54902a1,0x608144d,0x9468805,0x8cc609,0xe64000d,0x1b01251,0x1838c101,0x24880b3,0x10152017,0x101602c3,0x271c21,0x2a0a0d1,0x2c14151,0x10e3901,0x10d01a03,0x1a012a03,0x13404491,0x20c707,0x2920361,0xc00099d,0x418cc41,0x80458a5,0xc8a0419,0x15024a9,0x15812025,0x4227103]),
(31,#[0x1,0x28aae5b9,0x5c91cdc9,0x4738db83,0x72f1d243,0x2f8bb1d,0x716f4a85,0x36a61379,0x7b0cba07,0x3d216c2f,0x454dabd1,0x458ee627,0x3a4668bb,0x6a304f79,0xb2d9d69,0x2d0073f7,0x6fce00b5,0x16b9b4d1,0x1ef20c57,0x5d16625d,0x646771a3,0xbd5b2a3,0x743684bd,0x605d30df,0x1ec8656d,0x2152f68f,0x38dd1f41,0x424b8f4f,0x41db1ce3,0x13b3893b,0x1da75515])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-468) (-405)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-404) (-341)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-340) (-277)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-276) (-213)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-212) (-149)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-148) (-85)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-84) (-21)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis (-20) 43=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis 44 107=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis 108 171=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 172 235=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 236 299=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 300 363=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 364 403=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x9 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 1523710778649=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-468)) (u:=403) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-405)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-341)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-277)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-213)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-149)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-85)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-21)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤43
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤107
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤171
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤235
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤299
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤363
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
