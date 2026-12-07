import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1468325,543722,1129067,324393,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x1,0x6b1,0x789,0x533,0x2e9,0x24f,0x725,0x175,0x4cb,0x11f,0xd7]),
(13,#[0x1,0x548,0x10c8,0xa30,0x1842,0x816,0x720,0x138,0x1a04,0x1086,0x314,0x4c2,0x4a8]),
(17,#[0x1ffff,0x16ca9,0xce69,0x1e331,0x3c6b,0x1d117,0x1af03,0xa657,0x16ed,0xdda1,0x1a995,0x103d7,0x1a22f,0x158f1,0x331f,0x59cd,0x54db]),
(19,#[0x1,0x42f72,0x7158e,0x5d92a,0x3e076,0x259e6,0x32e6c,0x5b2d2,0xbf94,0x3c6b8,0x1d63c,0x29fd0,0x4b4da,0x3674c,0x679a4,0x6e07c,0x549ba,0x71a8e,0x4ef42]),
(23,#[0x7fffff,0x667065,0x283c3b,0x1fa161,0x58854f,0x2d6487,0x3be89,0x49da51,0x3390d5,0x45c927,0x18e23d,0x53522b,0x544acb,0x3c4719,0x6493a3,0x2b09cd,0xa5b93,0x117dc1,0x6126b5,0x72a11b,0x685f9,0x5c3c15,0x260e67]),
(29,#[0x1,0x1bbfa676,0xe3e3fbe,0x1ecfdc6e,0x7f56ff4,0x1b7f27ba,0x1bf296fe,0x13c7f4fe,0x14fffd98,0x16dfabda,0xe3defec,0x1df6f9cc,0xb3efd76,0x15f5f2ee,0x1d3ad5fe,0x1fead72e,0x1dd3ebea,0x1bafdf34,0xce7dbee,0xdfdef1c,0x16f57eda,0x66fffca,0x1fcbf8f2,0x1fda53f6,0x17793fb6,0xbfdabf8,0x1d8efcde,0x1f7f1f1c,0x1b997f76]),
(31,#[0x7fffffff,0x56f829e0,0x2669fe80,0x3565a196,0x5d7c6882,0x474312de,0x4e236936,0x6b958e50,0x36e26aa4,0x3e3555a,0x212e715e,0x3f98c0b8,0x34e90d1e,0x729dd888,0x68de9322,0x18373678,0x1e6cec18,0x44c97b16,0x111bb94e,0x78b0972c,0x1d0319fc,0x7a8e7484,0x5aaac7c0,0x2556476c,0xa71a9d6,0x6c96c472,0x7b48c2e2,0x41163eba,0x6985a6ac,0x17f9664,0x7941f6a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12241 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12241 basis (-392) (-329)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12241 basis (-328) (-265)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12241 basis (-264) (-201)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12241 basis (-200) (-137)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12241 basis (-136) (-73)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12241 basis (-72) (-9)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12241 basis (-8) 55=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12241 basis 56 119=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12241 basis 120 183=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12241 basis 184 247=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12241 basis 248 311=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12241 basis 312 375=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12241 basis 376 439=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12241 basis 440 503=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12241 basis 504 567=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12241 basis 568 631=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12241 basis 632 695=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12241 basis 696 759=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 12241 basis 760 816=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12241x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12241 1354332 1056597330277=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-392)) (u:=816) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-329)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-265)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-201)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-137)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-73)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-9)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤55
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤119
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤183
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤247
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤311
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤375
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤439
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤503
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤567
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤631
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤695
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤759
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
