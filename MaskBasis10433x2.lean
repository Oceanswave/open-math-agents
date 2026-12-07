import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2435268,221047,447778,204239,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x7f,0x26,0x1c,0x4a,0x52,0x38,0x64]),
(11,#[0x1,0x475,0x713,0x1d3,0x3a5,0x749,0x12f,0x25d,0x4b9,0x48f,0x2e3]),
(13,#[0x1,0x831,0x701,0x1085,0xa9,0x1089,0x813,0x1205,0x443,0x541,0x843,0x39,0x305]),
(17,#[0x1ffff,0x1dee4,0xfcba,0x1ed56,0x6fec,0x13f96,0x1bb3c,0x1f70e,0x15e7a,0x179ea,0x1c3be,0xf376,0x1a7f2,0xdfd8,0x1aade,0x174fc,0x9dee]),
(19,#[0x7ffff,0x1c5ac,0x16e52,0x8ef4,0x4338e,0x5b454,0x45d1a,0x76c0c,0x740f4,0x4d9c4,0x239b2,0x2f02e,0x3036e,0x58ba2,0x2a2da,0x71cc2,0x2f710,0x4a768,0x35a38]),
(23,#[0x7fffff,0x2b09cd,0x49da51,0x260e67,0x6493a3,0x3be89,0x5c3c15,0x3c4719,0x2d6487,0x685f9,0x544acb,0x58854f,0x72a11b,0x53522b,0x1fa161,0x6126b5,0x18e23d,0x283c3b,0x117dc1,0x45c927,0x667065,0xa5b93,0x3390d5]),
(29,#[0x1,0x19044255,0x1a0c1191,0xe847041,0xb214381,0x119141b,0x17a21081,0x10c0ec21,0x122d6009,0x2962c81,0x1180b4d,0x1449389,0x9aa6021,0x4d1010f,0x1c528403,0x1008528f,0x1c2022c9,0x1019565,0x47248a1,0xcb40621,0x4d1a51,0x401ad13,0x10dc0c3,0x42117b,0x160a2621,0x70a135,0x83885d,0x2620c17,0xa908827]),
(31,#[0x1,0x556a5a56,0x3366399c,0x1c551c7e,0xf4b6978,0x6d935564,0x3f03776,0x5dc0eea2,0x14eb35ca,0x60cf927c,0x39b3961a,0x72d169d2,0x51fbf14,0x5fad2096,0x76f6e404,0x731f8ce0,0x731f8ce,0x20276f6e,0x6904b5fa,0x28fdf8a0,0x4b968b4e,0x5869cd9c,0x3e49f306,0x53acd728,0x457703ba,0x6eec0fc0,0x26aac9b6,0x1e96d2f0,0x7e38aa38,0x399c66cc,0x6a5a56aa])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10433 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10433 basis (-258) (-195)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10433 basis (-194) (-131)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10433 basis (-130) (-67)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10433 basis (-66) (-3)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10433 basis (-2) 61=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10433 basis 62 125=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10433 basis 126 189=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10433 basis 190 253=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10433 basis 254 317=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10433 basis 318 381=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10433 basis 382 445=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10433 basis 446 509=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10433 basis 510 522=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10433x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10433 1065648 1090557264459=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-258)) (u:=522) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-195)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-131)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-67)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-3)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤61
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤125
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤189
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤253
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤317
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤381
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤445
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤509
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
