import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5372684,396825,479396,30425,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x7ff,0x18e,0x7c,0x64c,0x552,0x4b4,0x2d2,0x4aa,0x326,0x3e0,0x718]),
(13,#[0x1fff,0x176e,0x1cfc,0xe7e,0x1fd2,0x1d76,0x17f4,0xbfa,0x1bae,0x12fe,0x1f9c,0xfce,0x1dba]),
(17,#[0x1ffff,0x12e9f,0xc37f,0x17679,0x13d57,0x1dc3b,0x9fcb,0xded5,0x193bd,0xf727,0xaded,0x14fe5,0x170ef,0x1aaf3,0x79bb,0x1fb0d,0x1e5d3]),
(19,#[0x1,0x18ed9,0x4794b,0x45f85,0x312ed,0x79893,0x7423b,0x22e57,0x4f471,0x34975,0x2e92d,0xe2f3,0x6a745,0x5c42f,0x4919f,0x3748d,0x21fa3,0x529e3,0x1b719]),
(23,#[0x7fffff,0x58b526,0x33849e,0x51e8ca,0x1a4bd4,0xe457c,0x6252ec,0x45f486,0x47d930,0x7d460c,0x11bd70,0x4e3a34,0x2c5c72,0xebd88,0x3062be,0xc9be2,0x612fa2,0x374a46,0x3ea270,0x2bd258,0x53178a,0x7921cc,0x64ad1a]),
(29,#[0x1fffffff,0x6cbbfbc,0x5f7c77a,0x197b9fd2,0x109fbdee,0x1ef3cfc4,0xb5dfb2e,0x1e3f537a,0xd535efe,0x1ded51be,0x1af7f83a,0xef9f476,0x176d8ede,0xfaecef2,0x1ba53fec,0xdff2976,0x13dcdd7c,0x1edc6dba,0x1b8be7dc,0x1707fbd6,0x1f62adee,0x1fdeb2ac,0x17b2bf1e,0x1d37eeb4,0x8fcf3de,0x1def7e42,0x12fe77a6,0x17b8fbe8,0xf7f74d8]),
(31,#[0x7fffffff,0x56d78c60,0x6278b62a,0x70d7e094,0x6d1c2ec4,0x57cf20c2,0x7e00e33a,0x4d199d54,0x2cf652b0,0x32f259d0,0x262af0ae,0x3b3214ba,0x7ead0544,0x10df92d8,0x61f31392,0x14f72598,0x19a4ef28,0x49c8cf86,0x1b49fb08,0x22a0b57e,0x5d284cdc,0x750f5464,0xb9a4f4c,0xd4a6f34,0x2ab998b2,0x5cc7007e,0x4304f3ea,0x237438b6,0x2907eb0e,0x546d1e46,0x631eb6a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13729 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13729 basis (-203) (-140)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13729 basis (-139) (-76)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13729 basis (-75) (-12)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13729 basis (-11) 52=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13729 basis 53 116=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13729 basis 117 180=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13729 basis 181 244=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13729 basis 245 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13729x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13729 1608638 546971423979=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-203)) (u:=245) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-140)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-76)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-12)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤52
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤116
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤180
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤244
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
