import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1960607,387219,1273415,95928,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x7f,0x19,0x43,0x25,0x25,0x43,0x19]),
(11,#[0x7ff,0x199,0x169,0x607,0x463,0x295,0x295,0x463,0x607,0x169,0x199]),
(13,#[0x1fff,0x1dba,0xfce,0x1f9c,0x12fe,0x1bae,0xbfa,0x17f4,0x1d76,0x1fd2,0xe7e,0x1cfc,0x176e]),
(17,#[0x1,0xeea5,0x6e3b,0x1ad71,0xf6f,0x14d97,0x1b729,0xf24f,0x1147f,0x1f8a3,0x1c93d,0x53b7,0x1a6cb,0x1dbc1,0x3ad7,0x171d9,0x95dd]),
(19,#[0x1,0xa57d,0x11dd3,0x49ae3,0x1712f,0x49d47,0x65c2d,0x5e615,0x126f5,0x7c18d,0x3183f,0x2f649,0x2867b,0x343a7,0x62b93,0x748e9,0x47593,0x4bb89,0x3ea51]),
(23,#[0x1,0x5c6da2,0x73e42c,0x39cd8a,0x3a0ef8,0x2e133e,0x5bc2e4,0x451dce,0x5edd40,0x6a4e8e,0xdad56,0xd7b64,0x26deb0,0x6ab5b0,0x717256,0x2bb7a,0x73b8a2,0x2743da,0x7cc874,0x1f705c,0x51b39c,0x3427ce,0x45b63a]),
(29,#[0x1,0xb7abf6d,0x77dbe73,0x19c7c7f7,0x5fcbf8f,0xeafaf97,0x1a1fd5bf,0xdaef27f,0x5dfead7,0xfedf94b,0x6f763bf,0x1cd375fb,0x1b314fff,0x1f76dccb,0x178e37f7,0x1bfb1c7b,0x14cedbbf,0x1ffca337,0x17ebb2cf,0x1f71bbd9,0x14a7edfd,0x1ad5fee9,0x1f93dd6d,0x1f6afe17,0x1a7d7d5d,0x1c7f4fe9,0x1bf8f8e7,0x139f6fb9,0xdbf57b5]),
(31,#[0x1,0x36e0e39c,0x5e2de950,0xb617bd2,0x76e919a2,0x73f75a,0x15cf7906,0x7ab65462,0x2b69ec86,0x92e3d3e,0x55153b4e,0x6e48e6e4,0x1763a0be,0x3fb0cba0,0x3b989e2c,0x69165b3a,0x5cda6896,0x347919dc,0x5d30dfc,0x7d05c6e8,0x27671276,0x72dca8aa,0x7cbc7490,0x613796d4,0x462a6d5e,0x609ef3a8,0x5aefce00,0x4598976e,0x4bde86d0,0xa97b47a,0x39c7076c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13633 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13633 basis (-202) (-139)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13633 basis (-138) (-75)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13633 basis (-74) (-11)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13633 basis (-10) 53=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13633 basis 54 117=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13633 basis 118 181=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13633 basis 182 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13633 basis 246 309=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13633 basis 310 373=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13633 basis 374 437=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13633 basis 438 501=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13633 basis 502 565=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13633 basis 566 629=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13633 basis 630 666=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13633x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13633 1591795 1017428544757=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-202)) (u:=666) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-139)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-75)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-11)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤53
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤117
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤181
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤245
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤309
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤373
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤437
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤501
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤565
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤629
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
