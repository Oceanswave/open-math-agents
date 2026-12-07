import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4040161,1238576,574833,177886,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x1,0x59,0x63,0x35,0x2d,0x47,0x1b]),
(11,#[0x7ff,0x4c5,0x21b,0x5c1,0x1c5,0x545,0x22b,0x239,0x3b,0x585,0x233]),
(13,#[0x1,0xef7,0x17b7,0x11ff,0xdbf,0x1ef9,0x1d5f,0x1eaf,0x7df,0x1f6d,0x1fe3,0x1b7b,0x1bdd]),
(17,#[0x1ffff,0xce69,0x3c6b,0x1af03,0x16ed,0x1a995,0x1a22f,0x331f,0x54db,0x16ca9,0x1e331,0x1d117,0xa657,0xdda1,0x103d7,0x158f1,0x59cd]),
(19,#[0x7ffff,0x1f390,0x56ba0,0x215b6,0x76688,0x5219e,0x1c536,0x68f48,0x6e2c2,0x2b86c,0x361d4,0x43476,0x12f16,0x6ca38,0x7984a,0x1166e,0x6da84,0x5d6a,0x9cf8]),
(23,#[0x7fffff,0x59be08,0x7682ca,0x516e94,0x2e78c4,0x4ccb58,0x764338,0x77a106,0x48f83a,0x3954d4,0x65b1e0,0x6b4f4,0x2f2d60,0x78da6,0x2b2a9c,0x5c1f12,0x6085ee,0x1cc26e,0x1ad332,0x231e74,0x29768a,0x53416e,0x107d9a]),
(29,#[0x1,0x1dfd33b6,0xf8fef9c,0x1fb8ddec,0x16ff43fa,0x13dd6dfc,0x1bfb7e52,0x1fd3c7f4,0x18a7ffec,0x15b7eaf6,0x1c7bdfd8,0x1f6f9cce,0x1f7ebb2c,0x17cbbabe,0x1abfdd3a,0x172eff56,0x1f5774fa,0xd375fbe,0x1cce7dbe,0x6fef78e,0x1bd5fb6a,0xdfff946,0xbf8f2fe,0x129fb7f6,0xfedaef2,0x17f0bfda,0xdeec77e,0xe7dfc7c,0x1b732fee]),
(31,#[0x7fffffff,0x129ca4db,0x4618d3e5,0x64e47389,0x712d5691,0x5059a0bf,0x3d25e861,0x30351fc5,0x3b1649a3,0x1ba10bb3,0x660067d7,0x288abc3d,0x5ee21c23,0x60b3f341,0xb555a33,0x3462d359,0x1acb462d,0x4c5aaad1,0x2cfcd07,0x4438477b,0x3c3d5115,0x6be60067,0x4dd085d9,0x459268dd,0x23f8ac0d,0x617a4bd,0x7d059a0b,0x96ab48f,0x11ce2727,0x27cb1863,0x5b253949])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13649 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13649 basis (-645) (-582)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13649 basis (-581) (-518)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13649 basis (-517) (-454)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13649 basis (-453) (-390)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13649 basis (-389) (-326)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13649 basis (-325) (-262)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13649 basis (-261) (-198)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13649 basis (-197) (-134)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13649 basis (-133) (-70)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13649 basis (-69) (-6)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13649 basis (-5) 58=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13649 basis 59 122=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13649 basis 123 186=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13649 basis 187 250=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13649 basis 251 299=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13649x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13649 1594598 2064701302011=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-645)) (u:=299) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-582)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-518)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-454)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-390)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-326)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-262)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-198)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-134)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-70)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-6)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤58
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤122
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤186
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤250
  · exact zone_clear z13 (by omega) h13
  exact zone_clear z14 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
