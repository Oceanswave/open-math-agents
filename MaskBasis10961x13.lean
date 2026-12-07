import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3143678,793751,358415,239561,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x1,0x2d5,0x19b,0x4e3,0x16d,0x707,0x60f,0x369,0x473,0x599,0x2b5]),
(13,#[0x1,0x720,0x4a8,0x816,0x4c2,0x1842,0x314,0xa30,0x1086,0x10c8,0x1a04,0x548,0x138]),
(17,#[0x1ffff,0x1536c,0x19cd2,0xc7c6,0xf1ac,0xbf44,0x1781e,0x17532,0x16ed0,0x2dda,0x132ba,0x1e07a,0x8bf4,0xd63c,0x18f8c,0x12ce6,0xdb2a]),
(19,#[0x1,0x365a5,0x1e693,0xac77,0x46b87,0x13755,0x1d9f,0x7e829,0x7429d,0x4d8cb,0x531b3,0x3942f,0x1417f,0x79b81,0x2aec9,0x61d63,0x6e351,0x49679,0x25a6d]),
(23,#[0x7fffff,0x5c98c6,0x62f096,0x746d48,0x2849be,0x2457e8,0x7b3068,0xde98c,0x49c574,0x1f4782,0x1d7462,0x527954,0x2a9e4a,0x462eb8,0x41e2f8,0x2ea392,0x3197b0,0x160cde,0x17ea24,0x7d9214,0x12b62e,0x690f46,0x63193a]),
(29,#[0x1,0x1886c144,0x1a0310b2,0x7c52840,0xb20452c,0x190a1c0a,0x4ea9088,0x845ec08,0x12392450,0x21e4d10,0xb580264,0x1742382,0x182e262,0x437030c,0x165080ca,0x14c0429a,0xc303b08,0x1191d060,0x10710ba0,0x99006b4,0x22c9e10,0x2892712,0x40de884,0x44255c8,0x140e1426,0xd288134,0x8528f8,0x13423016,0x8a0d846]),
(31,#[0x1,0x3b8d26d2,0xe9ed1a6,0x4eee3588,0x51a9c6bc,0x587d483e,0x25b9e8e8,0x301e2fce,0x7216cdd2,0x55b923b2,0x32c02ff6,0x28afba70,0x5c62dec2,0x61f3e464,0xe5552fc,0x34ca9a5e,0x7a59532c,0x3f4aaa70,0x2627cf86,0x437b463a,0xe5df514,0x6ff4034c,0x4dc49daa,0x4bb3684e,0x73f4780c,0x17179da4,0x7c12be1a,0x3d63958a,0x11ac7772,0x658b7970,0x4b64b1dc])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-799) (-736)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-735) (-672)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-671) (-608)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-607) (-544)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-543) (-480)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-479) (-416)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis (-415) (-352)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis (-351) (-288)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis (-287) (-224)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis (-223) (-160)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis (-159) (-96)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis (-95) (-32)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis (-31) 32=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 33 96=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis 97 160=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis 161 224=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 225 288=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 289 352=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 353 360=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x13 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 970080472993=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-799)) (u:=360) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-736)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-672)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-608)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-544)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-480)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-416)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-352)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-288)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-224)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-160)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-96)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-32)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤32
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤96
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤160
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤224
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤288
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤352
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
