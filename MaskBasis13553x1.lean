import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2469943,1230395,869984,276867,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x1,0xf,0x55,0x4d,0x33,0x2b,0x71]),
(11,#[0x1,0x35c,0x1f2,0x2e6,0x52e,0x792,0x49e,0x74a,0x674,0x4f8,0x3ac]),
(13,#[0x1fff,0xe,0x54,0x248,0x1110,0x424,0x1060,0x182,0x908,0x222,0x490,0xa80,0x1c00]),
(17,#[0x1,0x1d4ae,0xecdc,0xeb5c,0x7b78,0x197a6,0x13b72,0x1e49e,0x11fe2,0x11fe2,0x1e49e,0x13b72,0x197a6,0x7b78,0xeb5c,0xecdc,0x1d4ae]),
(19,#[0x1,0x22d9b,0x1c1cf,0x7a2f,0x17a55,0x39327,0x406fd,0x4aaa7,0x433b9,0x2c35b,0x5ac35,0x1dcc3,0x65553,0x3f603,0x64c9d,0x2a5e9,0x745e1,0x73839,0x59b45]),
(23,#[0x7fffff,0x1c19ad,0x43e453,0x20ef43,0x301bad,0x22d70d,0x5d10ad,0x24dd0d,0x4f4453,0x4f049b,0x1d08f3,0x4a6745,0x22e653,0x4f10b9,0x5920f3,0x4a22f3,0x30bb25,0x3508bb,0x30eb45,0x35d80d,0x42f705,0x4a27c3,0x359839]),
(29,#[0x1fffffff,0x1def437a,0x1a8fb7ec,0x1fdcfb28,0xf3756fa,0x1bddd93a,0x1fef8ec2,0x1ae3afec,0x13bc7dec,0x1f93ef94,0x1b6b8fce,0x1724bfde,0xafef2ae,0x2dfb7ae,0xe77f47a,0x178bfb9c,0x1d7b7ed0,0x1d53dfd4,0x1eff493a,0x1cfc75b6,0xa7df27e,0xdef8f72,0xdfd71d6,0x10dc7dfe,0x1726eef6,0x17dabb3c,0x537cefe,0xdfb7c56,0x17b0bdee]),
(31,#[0x1,0x322f7a26,0x1f4c0cbe,0xed2a96e,0x2fa65f4,0x33a5552e,0x44e9b65c,0x24dac6b6,0x1419ff98,0x211de3dc,0x1b1b8c76,0x79e85b42,0x6534b9d2,0x4fcae03a,0x5834e79c,0x43c2aeea,0x577543c2,0x39e72c1a,0x5c0753f2,0x4b9d2ca6,0x42da179e,0x6e31d8d8,0x3bc7b884,0x19ff9828,0x6d635b24,0x3a6d9722,0x74aaa5cc,0x2fa65f40,0x76954b70,0x7d3032f8,0x645ef44c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13553 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13553 basis (-655) (-592)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13553 basis (-591) (-528)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13553 basis (-527) (-464)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13553 basis (-463) (-400)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13553 basis (-399) (-336)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13553 basis (-335) (-272)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13553 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13553 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13553 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13553 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13553 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13553 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13553 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13553 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13553 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13553 basis 305 368=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13553 basis 369 432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13553 basis 433 463=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13553x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13553 1577804 447096405015=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-655)) (u:=463) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-592)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-528)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-464)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-400)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-336)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-272)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-208)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-144)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-80)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-16)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤48
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤112
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤176
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤240
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤304
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤368
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤432
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
