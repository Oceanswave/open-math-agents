import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1726934,768381,1121081,345575,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x3,0x5,0x9,0x11]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x1,0x7c8,0x2ea,0x7a4,0x4ce,0x1d6,0x6b8,0x732,0x25e,0x574,0x13e]),
(13,#[0x1fff,0x1f39,0xfe9,0x1e97,0x16eb,0x19cf,0xbb7,0x1b75,0x1ce7,0x15db,0x1a5f,0x5fd,0x73f]),
(17,#[0x1ffff,0x1a16e,0x1b654,0xcaea,0xb39a,0xf5e0,0x7c66,0x45fa,0x163c6,0x18f1a,0x17e88,0x198f8,0x1ebc,0x16734,0x15d4c,0xa9b6,0x1da16]),
(19,#[0x7ffff,0x1866d,0x43c53,0x48fc1,0x211af,0x49cd1,0x7580b,0x36455,0x1c475,0x549a5,0x2592b,0x2e239,0x2a26d,0x501af,0xb393,0x75885,0x3f13,0x4a3c3,0x36619]),
(23,#[0x7fffff,0x326f88,0x5f4868,0x2b46b2,0x62be60,0x4bb312,0x1ccf24,0x62075e,0x7c1c8a,0x2a98bc,0x258b8e,0xd25ea,0x57a4b0,0x71d1a4,0x3d1954,0x51383e,0x7ae046,0x24f338,0x48cdd2,0x67d46,0x4d62d4,0x1612fa,0x11f64c]),
(29,#[0x1,0xbdab6fd,0x73edf73,0x18e7dfc7,0x11fd3fa7,0x1abba7d7,0x1b57f0bf,0x15b7f27b,0xd5fee9d,0xfed29fb,0xe377b3f,0xcfbf5d9,0x1f28cdff,0x17f4cedb,0x1d8e3def,0x1def1c6f,0x16dccbfb,0x1fecc53f,0x6ebf7cd,0x1f37bb1d,0x17e52dfd,0xe5dfead,0x1793fb6b,0x1f43fab7,0x1af97757,0x197f2fe3,0x18fef9c7,0x13bedf39,0xfdb56f5]),
(31,#[0x1,0x725b258e,0x2e1962de,0x77722358,0x1cac53d6,0x4af86be,0x2e2f3b48,0x673f4780,0x13a5d9b4,0x3b553712,0x4034cdfe,0x2efa8a0e,0xded18ea,0x64c4f9f0,0x383f4aaa,0x4cb3d2ca,0x534bcd32,0x5552fc1c,0xf9f2326,0x5718b7b0,0x70515f74,0x7fb32c02,0x48ecaadc,0x2d9ba5c8,0x1e2fce6,0x12dcf474,0x7d61f520,0x6bca3538,0x1ac44eee,0x7b469874,0x71a4da4e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13009 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13009 basis (-462) (-399)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13009 basis (-398) (-335)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13009 basis (-334) (-271)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13009 basis (-270) (-207)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13009 basis (-206) (-143)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13009 basis (-142) (-79)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13009 basis (-78) (-15)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13009 basis (-14) 49=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13009 basis 50 113=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13009 basis 114 177=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13009 basis 178 241=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13009 basis 242 305=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13009 basis 306 369=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13009 basis 370 433=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13009 basis 434 497=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13009 basis 498 561=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13009 basis 562 625=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13009 basis 626 675=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13009x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13009 1483767 1558733686943=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-462)) (u:=675) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-399)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-335)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-271)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-207)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-143)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-79)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-15)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤49
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤113
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤177
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤241
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤305
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤369
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤433
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤497
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤561
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤625
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
