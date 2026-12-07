import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2287217,407116,662249,474234,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x7ff,0x463,0x607,0x199,0x295,0x169,0x169,0x295,0x199,0x607,0x463]),
(13,#[0x1,0x1380,0x82a,0xd02,0x644,0x342,0x28c,0xc50,0x10b0,0x898,0x102c,0x1504,0x72]),
(17,#[0x1ffff,0x62fa,0x5f46,0x973a,0x118be,0xe92e,0x125ce,0xb9d2,0xc5f4,0xbe8c,0x12e74,0x1ce92,0x1d25c,0x1f462,0x173a4,0x18be8,0x17d18]),
(19,#[0x7ffff,0x2dca4,0xce3a,0x2e8d4,0x40f4e,0x73648,0xdb98,0x16d2a,0x7105e,0x470d6,0x6b0e2,0x7a08e,0x54b68,0x19db0,0x126ce,0x72f02,0x2b174,0x5c730,0x253b4]),
(23,#[0x7fffff,0xda43d,0x10a7d9,0x419bc5,0x1751c9,0x388c5d,0x655293,0x747823,0x37a63,0x742457,0x5a91d1,0x64c635,0x2c6327,0xb895b,0x6a242f,0x465ec1,0x441e2f,0x494aa7,0x3a311d,0x138ae9,0x23d983,0x1be509,0x3c25b1]),
(29,#[0x1fffffff,0xc1208cc,0x2c05870,0xf40254,0x11629500,0xc08e442,0x6b990,0x138e108,0x919a022,0xa041964,0x16901206,0x24a21b0,0x54141a2,0x1c1c0418,0x14092a42,0x1095240a,0x6080e0e,0x1160a0a8,0x3611490,0x1812025a,0x9a60814,0x11016624,0x421c720,0x2675800,0x1089c40c,0x2a51a2,0xa900bc0,0x38680d0,0xcc4120c]),
(31,#[0x1,0x5c96c963,0x72e1962d,0x31ddc88d,0x6b1cac53,0x57c12be1,0x5a42e2f3,0xf019cfd,0x6cda13a5,0x26e24ed5,0x266ff403,0x75141cbb,0x768c750d,0x189f3e19,0x41fa5553,0x1967a595,0x29a5e699,0x4aaa5f83,0x187cf919,0x30ae316f,0x5d3828af,0x402ff665,0x2b724765,0x25c85b37,0x3f3980f1,0x4f47425b,0x7d483eb,0x4a3538d7,0x3113bb8d,0x3469874f,0x4693693b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11953 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11953 basis (-316) (-253)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11953 basis (-252) (-189)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11953 basis (-188) (-125)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11953 basis (-124) (-61)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11953 basis (-60) 3=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11953 basis 4 67=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11953 basis 68 131=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11953 basis 132 195=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11953 basis 196 259=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11953 basis 260 323=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11953 basis 324 387=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11953 basis 388 451=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11953 basis 452 514=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11953x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 11953 1306818 549996061324=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-316)) (u:=514) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-253)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-189)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-125)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-61)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤3
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤67
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤131
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤195
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤259
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤323
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤387
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤451
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
