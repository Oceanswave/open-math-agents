import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1855495,1188167,740406,120097,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x1,0x4d,0x71,0x55,0x2b,0xf,0x33]),
(11,#[0x1,0x699,0x3c9,0x723,0xeb,0x257,0x6a5,0x571,0x44f,0x13d,0x197]),
(13,#[0x1,0x1d5f,0x1bdd,0x1ef9,0x1b7b,0xdbf,0x1fe3,0x11ff,0x1f6d,0x17b7,0x7df,0xef7,0x1eaf]),
(17,#[0x1,0x1e67d,0xbf5b,0xff63,0x133ef,0x1fd8d,0x13eaf,0x7d5f,0x1d6d7,0x1adaf,0x1eaf9,0x1d5f3,0xc6ff,0x1df33,0x11bfd,0x16bf5,0xf99f]),
(19,#[0x7ffff,0x6cc32,0x28f0e,0x1f898,0x5885e,0x67262,0x6be8,0x136aa,0x2395c,0x25696,0x696a4,0x3a9c4,0x556c8,0x17d60,0x464e6,0x7a11a,0x191f8,0x70f14,0x4c336]),
(23,#[0x7fffff,0xec46e,0x10bcf4,0x4c8be8,0x52559a,0x2184fe,0x65f4c0,0x2c78d2,0x334966,0x748f12,0x1857d4,0x554e1c,0x3872aa,0x2bea18,0x48f12e,0x6692cc,0x4b1e34,0x32fa6,0x7f2184,0x59aa4a,0x17d132,0x2f3d08,0x762370]),
(29,#[0x1fffffff,0xceb0002,0x282a22c,0x10d80928,0x4260472,0x18cc4120,0x8438e40,0x203838c,0x9035a4,0x15008b14,0x1a038680,0x12202cc4,0x254902a,0x20cb228,0x25407a,0x1780a900,0x5134c10,0x15024a90,0x8cd0112,0x587016,0xa34402a,0x96b0240,0xc707010,0x9c7084,0x1208cc6,0x13881908,0x52406c2,0xd115050,0x100035cc]),
(31,#[0x1,0x6266f5a2,0x7d196c2c,0x53b0e93a,0x3ef206d2,0x36aa333a,0x764b8f44,0x67d611b4,0xabcfb0c,0x3140ff8e,0xf2d8dcc,0x4f1adf02,0x6a7d309a,0x2a06eafa,0x292be738,0xf51b3aa,0x55cd8af0,0x1ce7d494,0x5f576054,0x590cbe56,0x40fb58f2,0x33b1b4f0,0x71ff028c,0x30df3d50,0x2d886be6,0x22f1d26e,0x5ccc556c,0x4b604f7c,0x5c970dca,0x343698be,0x45af6646])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11489 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11489 basis (-1038) (-975)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11489 basis (-974) (-911)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11489 basis (-910) (-847)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11489 basis (-846) (-783)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11489 basis (-782) (-719)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11489 basis (-718) (-655)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11489 basis (-654) (-591)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11489 basis (-590) (-527)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11489 basis (-526) (-463)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11489 basis (-462) (-399)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11489 basis (-398) (-335)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11489 basis (-334) (-271)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11489 basis (-270) (-207)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11489 basis (-206) (-143)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11489 basis (-142) (-79)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11489 basis (-78) (-15)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11489 basis (-14) 49=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11489 basis 50 113=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11489 basis 114 177=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11489 basis 178 241=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11489 basis 242 305=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11489 basis 306 369=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 11489 basis 370 433=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 11489 basis 434 497=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 11489 basis 498 561=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 11489 basis 562 625=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 11489 basis 626 647=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11489x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11489 1231468 598451183226=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1038)) (u:=647) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-975)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-911)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-847)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-783)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-719)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-655)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-591)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-527)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-463)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-399)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-335)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-271)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-207)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-143)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-79)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-15)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤49
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤113
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤177
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤241
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤305
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤369
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤433
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤497
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤561
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤625
  · exact zone_clear z25 (by omega) h25
  exact zone_clear z26 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
