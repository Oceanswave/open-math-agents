import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1532000,729927,595777,553703,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x7ff,0x4aa,0x64c,0x718,0x2d2,0x7c,0x3e0,0x4b4,0x18e,0x326,0x552]),
(13,#[0x1,0xc60,0x1680,0xb4,0x8a2,0x1818,0x512,0x1228,0x606,0x1144,0xb40,0x5a,0x18c]),
(17,#[0x1,0x14aee,0xdc76,0x1c75a,0x3dbc,0xbd36,0x1b94e,0xf792,0x147f8,0x7f8a,0x127bc,0x1ca76,0x1b2f4,0xf6f0,0x16b8e,0x1b8ec,0x1dd4a]),
(19,#[0x1,0x1b197,0x169b5,0x214ef,0x16799,0x5053f,0xd477,0x6cf81,0x563c3,0x6aa4d,0x32557,0x43c6b,0x1f37,0x6e2b1,0x7ca0b,0x19e69,0x77285,0x2d969,0x698d9]),
(23,#[0x7fffff,0x23ae8c,0x5c4ad8,0x6306f4,0x66f160,0x49be50,0x3c5f10,0x72631a,0x293caa,0x3690f4,0x74938a,0x4485fa,0x5fa122,0x51c92e,0x2f096c,0x553c94,0x58c64e,0x8fa3c,0xa7d92,0x68f66,0x2f60c6,0x1b523a,0x3175c4]),
(29,#[0x1fffffff,0x160004ce,0x8b05054,0x436024a,0x13023910,0x120c662,0x8438e4,0x707182,0xd690120,0xa54022c,0x101c3406,0x2cc4910,0x5425490,0x4196450,0x1501e804,0x805e02a,0x289a608,0x24a90a8,0x2248cd0,0x180b0e02,0xd100a94,0x12025ac,0x10638380,0x9c70840,0x1198c120,0x2271032,0x14901b08,0xa828344,0x1cc8001a]),
(31,#[0x1,0x5cdf5038,0x33a0a7ea,0x34db9ab0,0x4e1fdc44,0x36d789c4,0x4b64e78a,0x5d69067c,0x71f812ba,0x2e73d0b4,0x4a69f23a,0x63b431ae,0x749f6864,0x58f6159a,0x22b63dd2,0x23f760d4,0x2b06efc4,0x4bbc6d44,0x59a86f1a,0x2616f92e,0x758c2dc6,0x5c4f9652,0x2d0bce74,0x5d481f8e,0x3e6096ba,0x51e726d2,0x2391eb6c,0x223bf872,0xd59db2c,0x57e505cc,0x1c0afb3a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-734) (-671)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-670) (-607)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-606) (-543)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-542) (-479)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-478) (-415)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-414) (-351)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis (-350) (-287)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis (-286) (-223)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis (-222) (-159)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis (-158) (-95)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis (-94) (-31)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis (-30) 33=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis 34 97=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 98 161=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis 162 225=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis 226 289=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 290 353=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 354 417=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 418 481=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10961 basis 482 545=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10961 basis 546 599=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x4 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 316280960168=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-734)) (u:=599) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-671)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-607)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-543)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-479)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-415)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-351)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-287)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-223)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-159)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-95)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-31)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤33
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤97
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤161
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤225
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤289
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤353
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤417
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤481
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤545
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
