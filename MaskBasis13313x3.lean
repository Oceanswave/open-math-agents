import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3328877,1192604,568233,392389,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x13,0xd,0xd,0x13]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x1,0x1b3,0x52d,0x41f,0x671,0x2ad,0x355,0xe7,0x783,0x34b,0x4d9]),
(13,#[0x1,0x1e3f,0xff5,0x16df,0x17bb,0x1ded,0x19f7,0x1be7,0xdef,0x177b,0x1edb,0xbfd,0x1f1f]),
(17,#[0x1,0x6e3b,0xf6f,0x1b729,0x1147f,0x1c93d,0x1a6cb,0x3ad7,0x95dd,0xeea5,0x1ad71,0x14d97,0xf24f,0x1f8a3,0x53b7,0x1dbc1,0x171d9]),
(19,#[0x1,0x63639,0x685e3,0x3bb03,0x3dc07,0xd3cb,0x5a8ad,0x1b365,0xaa3f,0x265ab,0x55a65,0x7c551,0x26cd9,0x3515b,0x53cb1,0x603bd,0x40ddd,0x47a17,0x1c6c7]),
(23,#[0x1,0x6d49d1,0x69f321,0x3e1d07,0x2d86ab,0x363a8b,0x5ba817,0x1d0f69,0x1ce6c5,0x26deb,0x4e684f,0x39d147,0x628b9d,0x721673,0x57b641,0x236739,0x16f0b9,0x6815db,0x515c6d,0x5561b5,0x60b87d,0x4cf97,0xb92b7]),
(29,#[0x1,0xfdb56f5,0x13bedf39,0x18fef9c7,0x197f2fe3,0x1af97757,0x1f43fab7,0x1793fb6b,0xe5dfead,0x17e52dfd,0x1f37bb1d,0x6ebf7cd,0x1fecc53f,0x16dccbfb,0x1def1c6f,0x1d8e3def,0x17f4cedb,0x1f28cdff,0xcfbf5d9,0xe377b3f,0xfed29fb,0xd5fee9d,0x15b7f27b,0x1b57f0bf,0x1abba7d7,0x11fd3fa7,0x18e7dfc7,0x73edf73,0xbdab6fd]),
(31,#[0x7fffffff,0x314ca35d,0x4e0731f1,0xfc45751,0x25a9552b,0x5833e60d,0x11bfb121,0x72227e07,0x19338cc7,0x498d3cb1,0x76940a5b,0x26c93655,0x47038eab,0x45a34ba5,0x3f5c081d,0x785a4b43,0x42d25a1f,0x38103afd,0x25d2c5a3,0x5571c0e3,0x2a6c9365,0x5a50296f,0xd3cb193,0x6331cc99,0x607e444f,0x48dfd89,0x3067cc1b,0x54aa95a5,0xaea23f1,0xf8ce073,0x3ac5328d])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13313 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13313 basis (-670) (-607)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13313 basis (-606) (-543)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13313 basis (-542) (-479)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13313 basis (-478) (-415)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13313 basis (-414) (-351)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13313 basis (-350) (-287)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13313 basis (-286) (-223)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13313 basis (-222) (-159)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13313 basis (-158) (-95)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13313 basis (-94) (-31)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13313 basis (-30) 33=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13313 basis 34 97=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13313 basis 98 161=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13313 basis 162 225=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13313 basis 226 289=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13313 basis 290 319=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13313x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 13313 1536080 1270063538937=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-670)) (u:=319) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-607)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-543)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-479)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-415)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-351)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-287)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-223)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-159)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-95)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-31)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤33
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤97
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤161
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤225
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤289
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
