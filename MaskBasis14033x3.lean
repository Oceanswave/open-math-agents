import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2345782,53399,1169884,358751,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x7ff,0xda,0x14e,0x68a,0x76,0x334,0x2cc,0x6e0,0x516,0x728,0x5b0]),
(13,#[0x1fff,0x221,0x421,0x7,0x481,0x1041,0x15,0xa01,0x83,0x49,0x1801,0x109,0x111]),
(17,#[0x1,0x28ff,0x5775,0x1927b,0x11d9b,0xe53b,0xb5c7,0xcbd3,0x1c1ed,0xde0f,0x12f4d,0x18eb5,0x1729d,0x166e3,0x17927,0xbba9,0x1fc51]),
(19,#[0x7ffff,0x4a38d,0x748d1,0x103e7,0x2f309,0x5c585,0x57415,0x4dc45,0x58ae1,0x4856d,0x36a13,0x751b,0x223b3,0x282eb,0x21a3b,0x10cf5,0x67c09,0xb12f,0x31c53]),
(23,#[0x1,0x5ad133,0x238da7,0x58f82b,0x594e95,0x17416f,0x6284ef,0x5b4f5,0x76c331,0x59ee09,0x33e75,0x2b3a1d,0x385cd5,0x2e7cc1,0x10779b,0xcc36f,0x2f2da1,0x772147,0x7682e9,0x29729b,0x541f1b,0x65b1c5,0x4c8b5b]),
(29,#[0x1fffffff,0x11b6ebdb,0x1c4f79e7,0xf657e3d,0x1fc1d6bd,0x1d17b8fb,0x17fca5d9,0x19fd2cbd,0x1bbec55b,0xa9af7f3,0xfc85def,0x193ebb3b,0xcbbfbc3,0x19f73717,0xe5aefd9,0x6fdd69d,0x1a3b3be7,0x10f7f74d,0x17375f27,0x1dee84fd,0x13fbd655,0x16a8df77,0xf4d2fe7,0x6e94ffb,0x17c77a2f,0xf5ae0ff,0xf1fa9bd,0x19e7bc8f,0x16f5db63]),
(31,#[0x1,0x5834bf32,0x67d50f24,0x79c8d12e,0x287fa632,0x37197aa8,0x7b83a4d4,0x33c1959e,0x4c942fae,0x1748cef8,0x1f6e46c2,0x351e7d48,0x6e9ad11a,0x3ae7e4a,0x4b1be156,0x2e63af24,0x24f5c674,0x6a87d8d2,0x527e75c0,0x588b5976,0x12be78ac,0x436276f8,0x1f7312e8,0x75f42932,0x79a983cc,0x2b25c1de,0x155e98ec,0x4c65fe14,0x748b139e,0x24f0abe6,0x4cfd2c1a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14033 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14033 basis (-25) 38=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14033 basis 39 102=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14033 basis 103 166=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14033 basis 167 230=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14033 basis 231 294=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14033 basis 295 358=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14033 basis 359 422=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14033 basis 423 486=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14033 basis 487 550=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14033 basis 551 561=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14033x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 14033 1662362 277168425352=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-25)) (u:=561) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤38
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤102
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤166
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤230
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤294
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤358
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤422
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤486
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤550
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
