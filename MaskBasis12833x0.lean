import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2171740,797341,757484,587397,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x3e2,0x4ae,0x4bc,0x65c,0x1ae,0x758,0x3a6,0x3d2,0x752,0x47c]),
(13,#[0x1,0x891,0x303,0x1181,0x2d,0x289,0x80b,0x1405,0x451,0xd01,0x63,0x1031,0x245]),
(17,#[0x1,0x15dd4,0x1d9b8,0x171d6,0x1ede0,0x1365e,0x1db94,0x1ef24,0x1fe28,0x51fe,0x93de,0xa76e,0x1e9b2,0x1ede,0x1ae3a,0x766e,0xaeea]),
(19,#[0x7ffff,0x746a2,0x6e606,0x1ad1c,0x68a96,0x172f0,0x129da,0x338e8,0x6c91c,0x5ee2,0x477a0,0x38936,0x171cc,0x5b948,0xf4e8,0x69516,0x38b58,0x60676,0x4562e]),
(23,#[0x1,0x19db98,0x47c3e2,0x687e16,0x257ea4,0x52db4a,0x7c813e,0x36a56c,0x5c663a,0x1b3cd8,0x6718e6,0x2ba5d4,0x2ba5d4,0x6718e6,0x1b3cd8,0x5c663a,0x36a56c,0x7c813e,0x52db4a,0x257ea4,0x687e16,0x47c3e2,0x19db98]),
(29,#[0x1fffffff,0x4eb7bbb,0x15c7e76d,0x1978bfb9,0x1c9f94fb,0x1ed5d9e5,0xf5def43,0x1e3b0bfd,0xb925fef,0x1da1d7b7,0x1be3dc9b,0x1e29be77,0x16fd9a8f,0xb8ebfb3,0xae57f79,0x7bfa9d5,0x137f5c75,0x1c566fdb,0x1b9f651f,0x164ef1f7,0x1b7ae16f,0x1dfe9275,0xff4371f,0x10bdeebd,0x9e6eadf,0x17ca7e4f,0x77f47a7,0xdb9f8eb,0x1777b5c9]),
(31,#[0x1,0x5d959256,0x63a69336,0x38cf54e8,0x690f8d3c,0x7c556ce0,0x1b90f4ea,0x19497cce,0x68d305fa,0x46fe8ab0,0x3ef07622,0x20753df8,0x579ad644,0x15f73606,0x17d270d6,0x72ef8914,0x2891f74e,0x6b0e4be8,0x606cefa8,0x226b59ea,0x1fbcae04,0x446e0f7c,0xd517f62,0x5fa0cb16,0x733e9298,0x572f09d8,0x736aa3e,0x3cb1f096,0x172af31c,0x6cc965c6,0x6a49a9ba])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-500) (-437)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-436) (-373)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-372) (-309)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-308) (-245)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-244) (-181)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-180) (-117)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis (-116) (-53)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis (-52) 11=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis 12 75=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 76 139=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 140 203=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 204 267=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 268 331=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 332 395=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12833 basis 396 459=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12833 basis 460 475=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 2078535668143=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-500)) (u:=475) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-437)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-373)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-309)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-245)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-181)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-117)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-53)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤11
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤75
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤139
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤203
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤267
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤331
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤395
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤459
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
