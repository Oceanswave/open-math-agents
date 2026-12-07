import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3928221,868190,255921,108398,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x8,0x2,0x10,0x4]),
(7,#[0x1,0x66,0x3c,0x5a,0x5a,0x3c,0x66]),
(11,#[0x7ff,0x519,0x361,0x307,0x4a3,0x2d1,0xb5,0x453,0x60d,0x6d,0x18b]),
(13,#[0x1,0x17b7,0xdbf,0x1d5f,0x7df,0x1fe3,0x1bdd,0xef7,0x11ff,0x1ef9,0x1eaf,0x1f6d,0x1b7b]),
(17,#[0x1ffff,0x8c5f,0x317d,0x13a4b,0x117d1,0x1a4b9,0x92e7,0x4b9d,0x1d18b,0x1462f,0xe749,0x19d25,0x7497,0x2fa3,0x14973,0xfa31,0x1e8c5]),
(19,#[0x1,0xd9d3,0x15b2d,0x650bd,0x52679,0x7282f,0x2c771,0x40f9b,0x635c3,0x3b255,0x2a4dd,0x43ac7,0x59f03,0xee35,0x7414f,0x1e64b,0x3d0a7,0x34da9,0x4b9b1]),
(23,#[0x1,0x21f85b,0x4813ef,0x4f360d,0x25d457,0x18eae3,0x34aa5b,0x78a3e1,0x1833b7,0x112bf5,0x46d4ad,0x338c73,0x4e31cd,0x352b63,0x2fd489,0x6dcc19,0x7c51f,0x5a552d,0x475719,0x6a2ba5,0x306cf3,0x77c813,0x5a1f85]),
(29,#[0x1,0x1bfa676d,0x1e3fbe71,0x1dc6ef67,0xff43fab,0x1badbf93,0x1edf94b7,0x9e3fa7f,0x7ffecc5,0xfd5ed5b,0xf7f638f,0x1ce677db,0xbb2cfbf,0x1757d7cb,0x174eb57f,0x1fab5cbb,0x14fafabb,0x1f7cd375,0x16fb99cf,0x1c71bfbd,0x16adeafd,0x8cdfff9,0x1f97f1e5,0x1b4a7edf,0x127f6d77,0x157f0bfd,0x19bdd8ef,0x39f7f1f,0xdb997f7]),
(31,#[0x1,0x2b095f3c,0x19df05d2,0x4f0abe64,0x293f3ae,0x2b3ccf06,0x65fe1498,0x127ae33a,0x550dc65e,0x5c1de564,0x58df0ab4,0x5de72344,0x2932ebe8,0x4d688d6e,0x560d2fcc,0x6f886c4e,0x723611f6,0x33f4b06a,0x76b116b2,0x17d74c94,0x22c4e7ba,0x2d50fb1a,0x26a7b83a,0x7a63b0aa,0x5cc75e48,0x19287fa6,0x60f33cd4,0x75cfc940,0x267d50f2,0x4ba0fb98,0x3cfa90d4])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10321 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10321 basis (-1046) (-983)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10321 basis (-982) (-919)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10321 basis (-918) (-855)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10321 basis (-854) (-791)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10321 basis (-790) (-727)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10321 basis (-726) (-663)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10321 basis (-662) (-599)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10321 basis (-598) (-535)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10321 basis (-534) (-471)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10321 basis (-470) (-407)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10321 basis (-406) (-343)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10321 basis (-342) (-279)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10321 basis (-278) (-215)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10321 basis (-214) (-151)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10321 basis (-150) (-87)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10321 basis (-86) (-23)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10321 basis (-22) 41=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10321 basis 42 105=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10321 basis 106 169=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10321 basis 170 233=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10321 basis 234 297=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10321 basis 298 308=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10321x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10321 1048534 833539251179=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1046)) (u:=308) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-983)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-919)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-855)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-791)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-727)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-663)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-599)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-535)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-471)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-407)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-343)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-279)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-215)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-151)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-87)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-23)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤41
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤105
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤169
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤233
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤297
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
