import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨12313395,423263,116374,49793,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x1,0x4d,0x71,0x55,0x2b,0xf,0x33]),
(11,#[0x7ff,0x4b4,0x718,0x552,0x3e0,0x64c,0x326,0x7c,0x4aa,0x18e,0x2d2]),
(13,#[0x1,0x40b,0xc5,0x219,0x1013,0x825,0x161,0x1a1,0x905,0x1203,0x611,0x8c1,0x1409]),
(17,#[0x1ffff,0xfcba,0x6fec,0x1bb3c,0x15e7a,0x1c3be,0x1a7f2,0x1aade,0x9dee,0x1dee4,0x1ed56,0x13f96,0x1f70e,0x179ea,0xf376,0xdfd8,0x174fc]),
(19,#[0x7ffff,0x18e4e,0x4385e,0x44fc8,0x211fc,0x69cb0,0x7524a,0x264d6,0x1d570,0x54b34,0x2cd2a,0xeab8,0x6b264,0x524ae,0xd396,0x3f884,0x13f22,0x7a1c2,0x72718]),
(23,#[0x7fffff,0x18197d,0x439553,0x4fe43,0x311b87,0x12c78d,0x5430af,0x2cd525,0x4f4217,0x4d2599,0x1748f1,0x7a2645,0x22645f,0xf12e9,0x19a4b3,0x6842f3,0x24ab35,0x750c2b,0x31e349,0x61d88d,0x427f21,0x4aa9c3,0x3e9819]),
(29,#[0x1,0x1abfdd3a,0x1b732fee,0x17cbbabe,0xe7dfc7c,0x1f7ebb2c,0xdeec77e,0x1f6f9cce,0x17f0bfda,0x1c7bdfd8,0xfedaef2,0x15b7eaf6,0x129fb7f6,0x18a7ffec,0xbf8f2fe,0x1fd3c7f4,0xdfff946,0x1bfb7e52,0x1bd5fb6a,0x13dd6dfc,0x6fef78e,0x16ff43fa,0x1cce7dbe,0x1fb8ddec,0xd375fbe,0xf8fef9c,0x1f5774fa,0x1dfd33b6,0x172eff56]),
(31,#[0x7fffffff,0x217666e8,0x1c167e68,0x6ab48f12,0x17f41668,0x5aaad198,0x68dd8b24,0x64a72936,0x33ebe60,0x7b88708e,0x7389c9c8,0x430bd25e,0x68c5a6b2,0x2b0351fc,0x2c618d3e,0x15787aa2,0x455e1ea8,0x7cb18634,0x3f8ac0d4,0x4d65a316,0x7a4bd0c2,0x139391ce,0x710e11de,0x67d7cc0,0x6c94e526,0x24d1bb16,0x198b555a,0x16682fe8,0x48f12d56,0x167e6838,0x17666e84])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11329 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11329 basis (-385) (-322)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11329 basis (-321) (-258)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11329 basis (-257) (-194)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11329 basis (-193) (-130)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11329 basis (-129) (-66)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11329 basis (-65) (-2)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11329 basis (-1) 62=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11329 basis 63 106=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11329x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 11329 1205833 965112412135=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-385)) (u:=106) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-322)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-258)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-194)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-130)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-66)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-2)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤62
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
