import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5896540,1119783,268729,165811,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0xe,0x16,0x1a,0x1c]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x7ff,0x5b0,0x728,0x516,0x6e0,0x2cc,0x334,0x76,0x68a,0x14e,0xda]),
(13,#[0x1,0x104a,0x1844,0x628,0x1a10,0x134,0x4e0,0x1c8,0xb20,0x216,0x518,0x886,0x1482]),
(17,#[0x1,0xdafd,0x7df3,0x19f57,0x15fad,0xaf9f,0x1b1bf,0x1fb1b,0x1ccfb,0x17ccf,0x1637f,0x1f637,0x1e7d5,0xd7eb,0x1abe7,0x13ef9,0xfd6d]),
(19,#[0x7ffff,0xbd62,0x11cae,0x6c8aa,0x647e,0x6196c,0x2ce4c,0x5a592,0x17d6,0x1e29c,0x39478,0x6be80,0x49a5a,0x32734,0x36986,0x7e260,0x55136,0x75388,0x46bd0]),
(23,#[0x1,0x6c8bca,0x6df0c4,0x760f1a,0x28f2ba,0x66b2e8,0x7f2944,0x2f2f88,0xcc5ee,0x1257ba,0x2c7cca,0x185dd6,0x6bba18,0x533e34,0x5dea48,0x77a330,0x11f4f4,0x2294fe,0x174d66,0x5d4f14,0x58f06e,0x230fb6,0x53d136]),
(29,#[0x1,0x93241b0,0x12096d20,0x1e0f024,0x1c710608,0xa1c3850,0x150aa412,0x1990884c,0xa94a848,0x1ede0,0x7601b80,0x140aa28a,0xc980326,0x10c61198,0xa4a1852,0x12861494,0x66218c2,0x1930064c,0x1451540a,0x7601b8,0x1ede000,0x4854a54,0xc844266,0x1209542a,0x2870e14,0x418238e,0x903c1e0,0x12da412,0x3609324]),
(31,#[0x7fffffff,0x268e499b,0x1869c1ed,0x7b13a8d,0x52817cd3,0x11f08377,0x56eca53,0x1e3682e5,0x3758d107,0x282327e7,0x4207bf15,0x5c80baa7,0x506639ad,0x783aa931,0x42ac5e39,0x2944d4db,0x5b2b2295,0x1c7a3543,0xc955c1f,0x359c660b,0x655d013b,0x28fde043,0x67e4c415,0x608b1aed,0x27416c79,0x4a5376a1,0x6ec10f89,0x4b3e814b,0x315c8de1,0x37839619,0x59927165])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12097 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12097 basis (-838) (-775)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12097 basis (-774) (-711)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12097 basis (-710) (-647)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12097 basis (-646) (-583)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12097 basis (-582) (-519)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12097 basis (-518) (-455)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12097 basis (-454) (-391)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12097 basis (-390) (-327)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12097 basis (-326) (-263)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12097 basis (-262) (-199)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12097 basis (-198) (-135)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12097 basis (-134) (-71)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12097 basis (-70) (-7)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12097 basis (-6) 57=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12097 basis 58 121=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12097 basis 122 185=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12097 basis 186 201=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12097x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 12097 1330505 73773051990=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-838)) (u:=201) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-775)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-711)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-647)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-583)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-519)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-455)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-391)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-327)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-263)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-199)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-135)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-71)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-7)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤57
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤121
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤185
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
