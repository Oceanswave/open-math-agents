import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2831301,41110,453613,234616,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x1,0x66,0x3c,0x5a,0x5a,0x3c,0x66]),
(11,#[0x7ff,0x598,0x368,0x706,0x4e2,0x2d4,0x2b4,0x472,0x60e,0x16c,0x19a]),
(13,#[0x1,0x1bf6,0x1f3e,0x1dee,0xffc,0x17fa,0x1ede,0x1ede,0x17fa,0xffc,0x1dee,0x1f3e,0x1bf6]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x15d8d,0x1627b,0x24e75,0x437c5,0x3b41d,0x4971b,0x6690f,0x750b3,0x4f951,0xa9f3,0x4d0af,0x70967,0x58e93,0x382dd,0x23ec3,0x2e725,0x5e469,0x31ba9]),
(23,#[0x1,0x595c6a,0x729666,0x1cee8c,0x3e1c96,0x4cbbe,0x56e0f8,0x3d91c6,0x5ae916,0x694fd0,0x4565f4,0x17be44,0x227de8,0x2fa6a2,0xbf296,0x68975a,0x6389bc,0x1f076a,0x7dd320,0x69387c,0x317738,0x66694e,0x563a9a]),
(29,#[0x1,0x42117b,0x1019565,0x1449389,0x119141b,0xa908827,0x10dc0c3,0x1c2022c9,0x1180b4d,0xb214381,0x2620c17,0x401ad13,0x1008528f,0x2962c81,0xe847041,0x83885d,0x4d1a51,0x1c528403,0x122d6009,0x1a0c1191,0x70a135,0xcb40621,0x4d1010f,0x10c0ec21,0x19044255,0x160a2621,0x47248a1,0x9aa6021,0x17a21081]),
(31,#[0x1,0x1739e85a,0x566a1bc6,0x24477f0e,0x236d789c,0x4915b1ee,0x1d75207e,0x38b9bea0,0x1d4a69f2,0x4b930b7c,0x65835676,0x78a96c9c,0x6a23f76,0x5ae9f304,0x4fd4ce82,0x31aec768,0x16e3758c,0x41732bf2,0x20cf975a,0x6efc4560,0x3936951e,0x6e6ac1a6,0x3ed0c9d2,0x4f9652b8,0x57d9d1c,0x7e04aeb8,0x778da892,0x391eb6c4,0x70fee224,0x63d8566a,0x5a179ce8])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-42) 21=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis 22 85=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis 86 149=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis 150 213=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis 214 277=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis 278 341=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis 342 405=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis 406 464=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x15 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 62548165537=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-42)) (u:=464) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤21
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤85
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤149
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤213
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤277
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤341
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤405
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
