import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1098382,493309,837122,163833,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x7f,0x32,0xe,0x2a,0x54,0x70,0x4c]),
(11,#[0x1,0x1c7,0x3f,0x4cd,0x555,0x5a5,0x25b,0x2ab,0x333,0x7c1,0x639]),
(13,#[0x1fff,0x1ce7,0x1e97,0x5fd,0xbb7,0x1f39,0x15db,0x16eb,0x73f,0x1b75,0xfe9,0x1a5f,0x19cf]),
(17,#[0x1ffff,0x1d86f,0xbcf5,0x1cb4f,0x77b9,0xb7b5,0x1b877,0x1679b,0x14fcb,0x14fcb,0x1679b,0x1b877,0xb7b5,0x77b9,0x1cb4f,0xbcf5,0x1d86f]),
(19,#[0x1,0x7a0a7,0x2ec95,0x1a4cf,0xcb9b,0x54771,0x78d7,0x3dca1,0x54b4d,0x40ecf,0x73703,0x32d2b,0x53bd,0x6b1e1,0xee2b,0x59d31,0x73259,0x29375,0x6505f]),
(23,#[0x7fffff,0x631173,0x291f07,0x16b02f,0x5d8217,0x1768a5,0x22cdf,0x1996b1,0x26a395,0x41e369,0x426e39,0x3a9a0b,0x50595d,0x1c7643,0x16c783,0x29c565,0xd6999,0x7b3441,0x2516e9,0x6841bb,0x740d69,0x60f895,0x4e88c7]),
(29,#[0x1,0x6a98085,0xa2621b,0x103b0861,0x14062165,0x10464741,0x8403e29,0x2174107,0xc8114b1,0x144c8035,0x181590a1,0x12784045,0x7548441,0x4289271,0x102108bd,0xf442103,0x3924509,0x884ab9,0x8808793,0x1426a07,0xb004c8b,0x34a204d,0x1820ba11,0x51f0085,0xb89883,0x9a1180b,0x1843703,0x16119141,0x8406559]),
(31,#[0x7fffffff,0x63ca7416,0x3d1aa19c,0x56103df8,0x4ea343d8,0x2cfa052e,0x27795740,0x755263e0,0x30add94a,0x7165b324,0x8b1aedc,0x4adb2b22,0x193f3a82,0x4c34e0f6,0x3e277608,0x671982da,0x5b4198e6,0x106ee47c,0x6f072c32,0x415cfc98,0x44d4db52,0x3b758d10,0x24cda68e,0x529bb50c,0x7c64aae,0x2ea9ee4,0x74a05f34,0x1bc2c572,0x1fbc086a,0x398558bc,0x682e53c6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-653) (-590)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-589) (-526)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis (-525) (-462)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis (-461) (-398)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis (-397) (-334)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis (-333) (-270)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis (-269) (-206)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis (-205) (-142)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10001 basis (-141) (-78)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10001 basis (-77) (-14)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10001 basis (-13) 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10001 basis 51 114=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10001 basis 115 178=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10001 basis 179 242=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10001 basis 243 306=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10001 basis 307 370=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10001 basis 371 434=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10001 basis 435 498=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10001 basis 499 562=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10001 basis 563 626=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10001 basis 627 690=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10001 basis 691 754=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10001 basis 755 818=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10001 basis 819 882=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10001 basis 883 946=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10001 basis 947 1010=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10001 basis 1011 1074=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10001 basis 1075 1109=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x9 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 132021555777=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-653)) (u:=1109) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-590)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-526)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-462)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-398)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-334)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-270)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-206)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-142)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-78)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-14)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤50
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤114
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤178
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤242
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤306
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤370
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤434
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤498
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤562
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤626
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤690
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤754
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤818
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤882
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤946
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤1010
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤1074
  · exact zone_clear z26 (by omega) h26
  exact zone_clear z27 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
