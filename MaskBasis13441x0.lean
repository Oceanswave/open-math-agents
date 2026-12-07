import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2190755,449088,1103243,25212,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x1,0x2b,0x4d,0xf,0x71,0x33,0x55]),
(11,#[0x7ff,0x638,0x7c0,0x332,0x2aa,0x25a,0x5a4,0x554,0x4cc,0x3e,0x1c6]),
(13,#[0x1,0x1bde,0x1b7e,0x1fea,0x1f7c,0x7fe,0x1eee,0x1dde,0x1ff8,0xfbe,0x15fe,0x1fb6,0x1ef6]),
(17,#[0x1ffff,0xba7e,0x37f6,0x19e6e,0x1579e,0xefb8,0xb4fe,0x15bda,0x1c9de,0x1ee4e,0x16f6a,0x1fcb4,0x77dc,0x1e7aa,0x1d9e6,0x1bfb0,0x1f974]),
(19,#[0x1,0x2bb1a,0x589ec,0x273aa,0x37c58,0x683ae,0x5c6e4,0x487e6,0xb3ea,0x2a33e,0x7cc54,0x57cd0,0x67e12,0x2763a,0x75c16,0x1a3ec,0x55ce4,0x3791a,0x58dd4]),
(23,#[0x1,0x37507c,0xa3f72,0xef364,0x559d0e,0x31ed86,0x5bcba,0x38da74,0x7322d6,0x4da972,0x5b42bc,0x73e60a,0x5067ce,0x3d42da,0x4e95b2,0x6b44ce,0x2e5b1c,0x5d3da0,0x61b78c,0x70b9aa,0x26cf70,0x4efc50,0x3e0aec]),
(29,#[0x1fffffff,0x1351f6fd,0x1d3cdd5b,0xc2ff7c7,0x1bd93bc7,0x3f3b6d7,0x179572bf,0x17f47a73,0xf6fda1d,0x1bfd24eb,0x53ef93f,0xcdfd71d,0x1dae4ddd,0x17f14df3,0x1deebd85,0x86f5def,0x13eca3fb,0xeec9d6f,0xe3afecd,0x1f27df29,0x15c92ff7,0xe16fdbd,0x13978bfb,0x1f53aa7b,0x1adb73f1,0x18f726f7,0x18fbfd0d,0x16aecf2f,0xfdbe2b3]),
(31,#[0x1,0x59a86f1a,0x36d789c4,0x5d481f8e,0x4a69f23a,0xd59db2c,0x23f760d4,0x33a0a7ea,0x758c2dc6,0x5d69067c,0x51e726d2,0x749f6864,0x1c0afb3a,0x4bbc6d44,0x4e1fdc44,0x2d0bce74,0x2e73d0b4,0x223bf872,0x22b63dd2,0x5cdf5038,0x2616f92e,0x4b64e78a,0x3e6096ba,0x63b431ae,0x57e505cc,0x2b06efc4,0x34db9ab0,0x5c4f9652,0x71f812ba,0x2391eb6c,0x58f6159a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13441 basis (-245) (-182)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13441 basis (-181) (-118)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13441 basis (-117) (-54)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13441 basis (-53) 10=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13441 basis 11 74=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13441 basis 75 138=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13441 basis 139 202=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13441 basis 203 266=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13441 basis 267 330=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13441 basis 331 394=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13441 basis 395 458=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13441 basis 459 522=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13441 basis 523 586=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13441 basis 587 602=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13441x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 13441 1558286 1278177281203=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-245)) (u:=602) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-182)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-118)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-54)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤10
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤74
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤138
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤202
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤266
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤330
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤394
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤458
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤522
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤586
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
