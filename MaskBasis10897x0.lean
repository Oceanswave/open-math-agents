import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨31080300,453613,41110,35821,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x7ff,0x466,0x616,0x1d8,0x394,0x568,0x16a,0x29c,0x1b8,0x686,0x662]),
(13,#[0x1,0x1b7e,0x1f7c,0x1eee,0x1ff8,0x15fe,0x1ef6,0x1bde,0x1fea,0x7fe,0x1dde,0xfbe,0x1fb6]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x3a963,0x1bc8d,0x4e4ab,0x68fb,0x60b75,0x24ec7,0x784b3,0x57cd,0x18a9f,0x79519,0x33ea1,0x4d21f,0x63725,0x2ed07,0x5f161,0x55273,0x313d9,0x4695d]),
(23,#[0x1,0x2c7535,0x19a53b,0xbb9c3,0x1387cd,0x3a641f,0x41da8f,0x44de63,0x175ad1,0x652c2f,0x1a897d,0x6f4227,0x6442f7,0x3e9159,0x7434a7,0xb5ae9,0x467b23,0x715b83,0x78265d,0x33e1c9,0x439dd1,0x5ca599,0x2cae35]),
(29,#[0x1,0x40de884,0x14c0429a,0x12392450,0x1886c144,0x44255c8,0xc303b08,0x21e4d10,0x1a0310b2,0x140e1426,0x1191d060,0xb580264,0x7c52840,0xd288134,0x10710ba0,0x1742382,0xb20452c,0x8528f8,0x99006b4,0x182e262,0x190a1c0a,0x13423016,0x22c9e10,0x437030c,0x4ea9088,0x8a0d846,0x2892712,0x165080ca,0x845ec08]),
(31,#[0x1,0x51685e73,0x33563d85,0x5c449c3f,0xf5b6239,0x6f1b5125,0x63f02575,0x51c0afb3,0x14ae27cb,0x50c9d27d,0x39ab069b,0x73936951,0x2c1bbf11,0x4bad20cf,0x6657e505,0x371bac61,0x635d8ed,0x20a7ea67,0x7304b5d3,0x8fdd835,0xa96c9cf,0x5960d59d,0x3e4b930b,0x53e47529,0x4df5038b,0x2ea40fc7,0x248ad8f7,0x1c46daf1,0x7c39223b,0x21bc6acd,0x4e7a168b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-464) (-401)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-400) (-337)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-336) (-273)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-272) (-209)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis (-208) (-145)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis (-144) (-81)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis (-80) (-17)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis (-16) 42=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 1288577684636=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-464)) (u:=42) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-401)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-337)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-273)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-209)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-145)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-81)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-17)
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
