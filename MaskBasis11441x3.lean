import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1697383,968143,650179,406948,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x7ff,0x3e0,0x4aa,0x4b4,0x64c,0x18e,0x718,0x326,0x2d2,0x552,0x7c]),
(13,#[0x1fff,0x156f,0x1cdd,0xe7d,0x1bd3,0x1d37,0x17f1,0x3fb,0x1b2f,0x12f7,0xf9d,0xecf,0x1dab]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x705ba,0x3e546,0x1be2c,0x1ba96,0x1d276,0x42cfa,0x73aa4,0x469bc,0x2cfc2,0x43f34,0x3d962,0x255ce,0x5f342,0x6e4b8,0x695d8,0x347d8,0x62a7c,0x5da0e]),
(23,#[0x7fffff,0x50595d,0x631173,0x1c7643,0x291f07,0x16c783,0x16b02f,0x29c565,0x5d8217,0xd6999,0x1768a5,0x7b3441,0x22cdf,0x2516e9,0x1996b1,0x6841bb,0x26a395,0x740d69,0x41e369,0x60f895,0x426e39,0x4e88c7,0x3a9a0b]),
(29,#[0x1,0x1d7659f7,0x1bc9fdb5,0x7f4f1fd,0x1f7bc71b,0xf9c7c7f,0x15abfdd3,0x1dd8efcd,0x1abdab6f,0x337ffe5,0x17fa1fd5,0x174fafab,0x1ddb732f,0x1edf399d,0x1edfda53,0x1296fedf,0xe673edf,0x1d33b6ef,0x157d7cbb,0xafe17fb,0x9fffb31,0x1db56f57,0xcfdc6ef,0x12eff56b,0x1f8f8e7d,0x1638f7bf,0xfe3cbf9,0xb6fe4f7,0x1be69baf]),
(31,#[0x1,0x7dd3828a,0x6aa6e24e,0x3a7b4698,0x7c8c987c,0xce7e8f0,0x1a9c6bca,0x4d2f34ca,0x6be095f0,0x6e7a3a12,0x54e0fd2a,0x22358eee,0x16cdd2e4,0x31d437b4,0x25b258ee,0xbfd996,0x699bfd00,0x771a4da4,0x2dec2b8c,0x274bb368,0x7771ac44,0x54bf072a,0x485c5e76,0xfa907d6,0x532cf4b2,0x53d63958,0xf17e730,0x3e19313e,0x1962de5c,0x72476556,0x5141cbbe])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11441 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11441 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11441 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11441 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11441 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11441 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11441 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11441 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11441 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11441 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11441 basis 1281 1344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11441 basis 1345 1408=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 11441 basis 1409 1432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 1377179271979=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1432) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤64
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤128
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤192
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤256
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤320
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤384
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤448
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤512
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤576
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤640
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤704
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤768
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤832
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤896
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤960
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤1024
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤1088
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤1152
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤1216
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤1280
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤1344
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤1408
  · exact zone_clear z21 (by omega) h21
  exact zone_clear z22 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
