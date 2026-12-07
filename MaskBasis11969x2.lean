import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2656132,762583,578720,232743,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x7f,0xe,0x54,0x4c,0x32,0x2a,0x70]),
(11,#[0x7ff,0x2d4,0x19a,0x4e2,0x16c,0x706,0x60e,0x368,0x472,0x598,0x2b4]),
(13,#[0x1fff,0x1fb1,0xfab,0x1d97,0x6ef,0x1bcb,0xb9f,0x1e75,0x14f7,0x1dd9,0x1a6f,0x157d,0x37f]),
(17,#[0x1ffff,0x158f1,0xdda1,0x1d117,0x16ca9,0x331f,0x1a995,0x1af03,0xce69,0x59cd,0x103d7,0xa657,0x1e331,0x54db,0x1a22f,0x16ed,0x3c6b]),
(19,#[0x7ffff,0x2ac35,0x8d9b,0xf8c3,0x1494f,0x61743,0x5aad,0x1e623,0x1325d,0x6409f,0x79027,0x3a4c9,0x44679,0x355a1,0x42e87,0x72929,0x431f1,0x59b11,0x2c355]),
(23,#[0x7fffff,0x6b18c9,0x68da43,0x362e25,0x6c90a7,0x5fa89,0x5e2c19,0x3d8319,0x28e497,0x3c5f1,0x4462eb,0x12954f,0x72a949,0x574623,0xfa3c1,0x692715,0x18c1bd,0x18347b,0x115fa1,0x650937,0x24746d,0x425b17,0x1318d7]),
(29,#[0x1,0x1fbe71f1,0x1fab7fa1,0x17f6fca5,0x1fff6629,0x1b1c7bdf,0x1dfaecb3,0x1dd3ad5f,0x1ebeaee9,0x673edf7,0x1f6d5bd5,0x1f2fe3cb,0x1edaef27,0x11df9bdd,0xedb997f,0x1fa676dd,0xef67ee3,0x193dd6df,0x14f1fd3f,0xaf6adbf,0x1bedf399,0x5dd5f5f,0x1ead72ef,0x134dd7ef,0x1ef78e37,0x519bfff,0x94fdbfb,0x17fb57f,0x3e39f7f]),
(31,#[0x1,0x264a17d7,0x93d719d,0x4f353079,0x15834bf3,0x60ba4677,0x25aa1f63,0x5e564b83,0x1267d50f,0x308fb723,0x38149f9d,0xec2abd3,0x9779c8d,0x7521a8f3,0x32ed622d,0x7e1498cb,0x5319287f,0x3446b74d,0x4f1584af,0x3139ee91,0x4bd54371,0x39f9281d,0x44edf10d,0x70abe649,0x41d26a7b,0x46f855a5,0x6e625d07,0x4fd2c1a9,0x1e0cacf3,0x398ebc91,0x6be85265])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11969 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11969 basis (-589) (-526)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11969 basis (-525) (-462)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11969 basis (-461) (-398)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11969 basis (-397) (-334)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11969 basis (-333) (-270)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11969 basis (-269) (-206)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11969 basis (-205) (-142)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11969 basis (-141) (-78)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11969 basis (-77) (-14)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11969 basis (-13) 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11969 basis 51 114=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11969 basis 115 178=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11969 basis 179 242=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11969 basis 243 306=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11969 basis 307 370=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11969 basis 371 434=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11969 basis 435 447=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11969x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 11969 1309443 126787910106=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-589)) (u:=447) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-526)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-462)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-398)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-334)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-270)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-206)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-142)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-78)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-14)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤50
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤114
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤178
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤242
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤306
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤370
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤434
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
