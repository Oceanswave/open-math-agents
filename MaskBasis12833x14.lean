import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4139635,912046,502247,37602,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x1,0x5d2,0x32e,0x58e,0x4f4,0x3e4,0x27c,0x2f2,0x71a,0x74c,0x4ba]),
(13,#[0x1fff,0xc1,0x1003,0x121,0x805,0x211,0x409,0x409,0x211,0x805,0x121,0x1003,0xc1]),
(17,#[0x1ffff,0x142dd,0xd953,0x5753,0x139a5,0xbc0f,0x1198f,0xfd11,0x1c6b1,0x358f,0x22fd,0x1c663,0x1c0f5,0x9673,0x12ba9,0x12a6d,0xed0b]),
(19,#[0x7ffff,0x4d2d4,0x65b30,0x711d4,0x78728,0x56c8a,0x3f130,0x5f58,0x7ac42,0x73464,0x262ce,0x4235e,0x1afa0,0xc8fc,0x5136a,0x14e1e,0x2b88e,0xcda6,0x2b4b2]),
(23,#[0x1,0x6a9956,0x699996,0x563c6a,0x69c396,0x1766e8,0x723c4e,0xde7b0,0x2dc3b4,0x15e7a8,0x167e68,0x7a185e,0x7a185e,0x167e68,0x15e7a8,0x2dc3b4,0xde7b0,0x723c4e,0x1766e8,0x69c396,0x563c6a,0x699996,0x6a9956]),
(29,#[0x1fffffff,0xab7daaf,0x13666cff,0xaebaafd,0x1c78f5f5,0x1e4fb66d,0x666f77b,0x73dccef,0x1f91ff13,0x18ef9f71,0xfb496fb,0x157b7ab5,0x15b5b5e7,0x1c243fff,0x10f87edf,0x1edf87c3,0x1fff090f,0x19eb6b6b,0xb57b7ab,0x17da4b7d,0x3be7dc7,0x123fe27f,0x1dccef39,0x17bbd999,0xd9b7c9f,0xbebc78f,0xfd575d5,0x1fcd99b3,0x1d56fb55]),
(31,#[0x1,0x167963e1,0x162d7e83,0x2d67a913,0x177c48a7,0x420753df,0x4ce3292f,0x6a9d0e33,0x126a6eb5,0x39b551f,0x310d517f,0x6fa8c0d9,0x24e1ac5f,0x7bc1d889,0x28dc87a7,0x19b63a69,0x165c6d99,0x65e13b15,0x111b83df,0x7a358725,0x1b0315f7,0x7e8ab08d,0x78aad9c1,0x2d765649,0x4c70b957,0x7494c733,0x7bcae043,0x65123ee9,0x4895e6b5,0x417eb469,0x7c69e69])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-572) (-509)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-508) (-445)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-444) (-381)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-380) (-317)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-316) (-253)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-252) (-189)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis (-188) (-125)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis (-124) (-61)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis (-60) 3=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 4 67=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 68 131=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 132 195=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 196 259=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 260 315=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x14 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 601223065227=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-572)) (u:=315) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-509)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-445)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-381)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-317)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-253)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-189)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-125)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-61)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤3
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤67
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤131
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤195
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤259
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
