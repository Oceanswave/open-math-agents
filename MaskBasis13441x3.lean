import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4438184,1103243,449088,394403,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x6,0x14,0xa,0x18]),
(7,#[0x1,0x2d,0x59,0x47,0x63,0x1b,0x35]),
(11,#[0x7ff,0x31c,0x1f0,0x266,0x52a,0x692,0x496,0x54a,0x664,0xf8,0x38c]),
(13,#[0x1,0xdef,0x16df,0xbfd,0x19f7,0x1e3f,0x177b,0x17bb,0x1f1f,0x1be7,0xff5,0x1edb,0x1ded]),
(17,#[0x1ffff,0x9f97,0x161bf,0x13cdd,0x1cf55,0x10efb,0xd3f9,0x1daad,0x1b93b,0x17277,0xd56f,0x7f2d,0x17dc3,0xabcf,0xecf3,0x1f61b,0x1a7e5]),
(19,#[0x1,0x258dd,0xd379,0x67255,0x51f61,0x3ae0b,0x693b1,0x4b3f,0x7342b,0x73153,0x4a8cf,0x542cf,0x7cd21,0xdc97,0x5075d,0x6f8b,0x2a4e7,0x1ecb1,0x3b1a5]),
(23,#[0x1,0x63e0ae,0x284efc,0x7b826c,0x5cd570,0xdbc66,0x2e9ed0,0x7172d8,0x33b5a2,0x56ca74,0x50b69e,0x419f3a,0x5cf982,0x796d0a,0x2e536a,0x45adcc,0x1b4e8e,0xb7974,0x663db0,0xeab3a,0x3641de,0x3f7214,0x7507c6]),
(29,#[0x1fffffff,0x6fdbe2b,0x5f6aecf,0x1a1b8fbf,0x4def8f7,0x16e7e3ad,0xa754f7f,0x72f17f7,0x15c2dfb7,0x1deb925f,0x1ca7e4fb,0x1fb35c75,0x1275bddd,0x1b28fee7,0x1bd77bd,0xf7baf61,0x19dfc537,0xeef6b93,0xb8eb37f,0x17c9f94f,0x1e9275ef,0x1b7ed0eb,0x1bfa3d39,0x1fbcab95,0xd71f9db,0x1bc7dec9,0x1f7c7617,0x1cdd5be9,0x151f6fd9]),
(31,#[0x1,0x558f6159,0x362391eb,0x15d71f81,0x4b295c4f,0x5cd5834d,0x377e22b,0x3f282e65,0x31da18d7,0x69f304b5,0x62a5b273,0x64b930b7,0x540e2e6f,0x58f74915,0xefe1c91,0x39cf42d1,0xb42f39d,0x9387f71,0x2892ef1b,0x7674702b,0x6d0c9d27,0x4e4da547,0x2d20cf97,0x6b185b8d,0x267414fd,0x5447eec1,0x32c1ab3b,0x723a94d3,0x1f8eba9,0x5789c46d,0x1a86f1ab])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13441 basis (-602) (-539)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13441 basis (-538) (-475)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13441 basis (-474) (-411)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13441 basis (-410) (-347)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13441 basis (-346) (-283)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13441 basis (-282) (-219)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13441 basis (-218) (-155)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13441 basis (-154) (-91)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13441 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13441 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13441 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13441 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13441 basis 166 229=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13441 basis 230 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13441x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 13441 1558286 1778309543231=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-602)) (u:=245) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-539)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-475)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-411)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-347)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-283)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-219)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-155)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-91)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-27)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤37
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤101
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤165
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤229
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
