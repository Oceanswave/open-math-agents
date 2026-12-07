import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1781109,231689,681608,126545,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xe,0x16,0x1a,0x1c]),
(7,#[0x7f,0x25,0x19,0x43,0x43,0x19,0x25]),
(11,#[0x7ff,0x1c6,0x3e,0x4cc,0x554,0x5a4,0x25a,0x2aa,0x332,0x7c0,0x638]),
(13,#[0x1,0x138,0x548,0x1a04,0x10c8,0x1086,0xa30,0x314,0x1842,0x4c2,0x816,0x4a8,0x720]),
(17,#[0x1,0x1c766,0x1bc1e,0xedca,0xa3fc,0x13de4,0x17a6c,0x75ae,0x17752,0x12bba,0x1d6b8,0xd97a,0x9ef2,0xff14,0x14edc,0x1e0f6,0x19b8e]),
(19,#[0x7ffff,0x544da,0x27346,0x51e1c,0x592b4,0x1f832,0x6217a,0x23a9c,0x66d30,0x35f40,0x2fac,0xcb66,0x395c4,0x5e846,0x4c1f8,0x2d49a,0x3878a,0x62ce4,0x5b22a]),
(23,#[0x1,0x77c132,0x2b2fa4,0x5ad12e,0x5dce18,0x372966,0x238cf6,0x113ef4,0x76a3e0,0x58ea6a,0x4b3e1c,0x29fa1a,0x585f94,0x387cd2,0x56571a,0x7c56e,0x2f7c88,0x6f31c4,0x6694ec,0x1873ba,0x748b5a,0x25f4d4,0x4c83ee]),
(29,#[0x1,0xaa28aa0,0x2666422,0x8e38830,0x1430a4a4,0x1e0f0240,0x242a52a,0x1d806e,0xc906c12,0xc99930,0xaa412a8,0x143870a0,0x4318466,0x82412da,0x1ede,0x1ede0000,0x16d20904,0x19886308,0x143870a,0x5520954,0x32664c0,0x120d824c,0x1d806e00,0x15295090,0x903c1e,0x949430a,0x30471c4,0x11099990,0x1545154]),
(31,#[0x1,0x44e7ba45,0x6564b83b,0x189741f7,0x6d622d65,0x75c67449,0x1281d73f,0x6dc8d847,0x2cf33c19,0x21fe98c9,0x3f32b069,0x127855f3,0x531d8557,0x175f4293,0x79e2b095,0x52d50fb1,0xdf0ab4b,0x290d479f,0x4942fae9,0x6aa1b8cb,0x4faa1e49,0x160d4cfd,0x13197f85,0x183ccf35,0x621b13b7,0x7ceb8149,0x122e63af,0x26b446b7,0x6f82e919,0x5c1d26a7,0x225de723])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10753 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10753 basis (-247) (-184)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10753 basis (-183) (-120)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10753 basis (-119) (-56)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10753 basis (-55) 8=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10753 basis 9 72=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10753 basis 73 136=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10753 basis 137 200=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10753 basis 201 264=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10753 basis 265 328=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10753 basis 329 392=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10753 basis 393 456=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10753 basis 457 520=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10753 basis 521 584=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10753 basis 585 648=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10753 basis 649 712=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10753 basis 713 726=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10753x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10753 1115050 626183319759=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-247)) (u:=726) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-184)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-120)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-56)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤8
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤72
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤136
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤200
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤264
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤328
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤392
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤456
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤520
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤584
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤648
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤712
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
