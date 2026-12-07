import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1132082,255921,868190,455461,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x8,0x2,0x10,0x4]),
(7,#[0x1,0x36,0x1e,0x6a,0x56,0x78,0x6c]),
(11,#[0x7ff,0x598,0x368,0x706,0x4e2,0x2d4,0x2b4,0x472,0x60e,0x16c,0x19a]),
(13,#[0x1,0x17b7,0xdbf,0x1d5f,0x7df,0x1fe3,0x1bdd,0xef7,0x11ff,0x1ef9,0x1eaf,0x1f6d,0x1b7b]),
(17,#[0x1ffff,0xbe8c,0x62fa,0x12e74,0x5f46,0x1ce92,0x973a,0x1d25c,0x118be,0x1f462,0xe92e,0x173a4,0x125ce,0x18be8,0xb9d2,0x17d18,0xc5f4]),
(19,#[0x1,0xcb9b,0x54b4d,0x53bd,0x73259,0x7a0a7,0x54771,0x40ecf,0x6b1e1,0x29375,0x2ec95,0x78d7,0x73703,0xee2b,0x6505f,0x1a4cf,0x3dca1,0x32d2b,0x59d31]),
(23,#[0x1,0x2da1f8,0x9f7c8,0x679b06,0x15d2ea,0x3ab8cc,0x6d2a96,0x7c3e28,0x676e6,0x52257e,0x4ad8da,0x38c736,0x6ce31c,0x5b1b52,0x7ea44a,0x676e60,0x147c3e,0x6954b6,0x331d5c,0x574ba8,0x60d9e6,0x13ef90,0x1f85b4]),
(29,#[0x1,0xedb997f,0x3e39f7f,0x11df9bdd,0x17fb57f,0x1edaef27,0x94fdbfb,0x1f2fe3cb,0x519bfff,0x1f6d5bd5,0x1ef78e37,0x673edf7,0x134dd7ef,0x1ebeaee9,0x1ead72ef,0x1dd3ad5f,0x5dd5f5f,0x1dfaecb3,0x1bedf399,0x1b1c7bdf,0xaf6adbf,0x1fff6629,0x14f1fd3f,0x17f6fca5,0x193dd6df,0x1fab7fa1,0xef67ee3,0x1fbe71f1,0x1fa676dd]),
(31,#[0x1,0x23cfa90d,0x4c4ba0fb,0x79267d5,0x64a075cf,0x19e6a60f,0x143fd319,0x663af245,0x3d31d855,0x69353dc1,0x4696a87d,0x1ee91627,0x53250beb,0x445acbb5,0x7d2c1a99,0x48d847db,0x5be21b13,0x195834bf,0x2dd35a23,0x57d0a4cb,0x64689779,0x3e156963,0x3bcac97,0x2a1b8cbd,0x224f5c67,0x18cbfc29,0x70656799,0x73ae0527,0x2be649e1,0x5f05d233,0x3095f3c5])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10321 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10321 basis (-308) (-245)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10321 basis (-244) (-181)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10321 basis (-180) (-117)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10321 basis (-116) (-53)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10321 basis (-52) 11=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10321 basis 12 75=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10321 basis 76 139=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10321 basis 140 203=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10321 basis 204 267=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10321 basis 268 331=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10321 basis 332 395=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10321 basis 396 459=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10321 basis 460 523=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10321 basis 524 587=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10321 basis 588 651=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10321 basis 652 715=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10321 basis 716 779=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10321 basis 780 843=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10321 basis 844 907=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10321 basis 908 971=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10321 basis 972 1035=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10321 basis 1036 1046=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10321x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10321 1048534 258750122731=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-308)) (u:=1046) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-245)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-181)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-117)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-53)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤11
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤75
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤139
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤203
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤267
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤331
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤395
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤459
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤523
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤587
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤651
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤715
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤779
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤843
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤907
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤971
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤1035
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
