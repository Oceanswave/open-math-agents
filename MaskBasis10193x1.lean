import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1757703,1004188,407343,341606,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x1,0x6a,0x6c,0x1e,0x78,0x36,0x56]),
(11,#[0x7ff,0x781,0x2a9,0x525,0x4c9,0xc7,0x631,0x133,0x24b,0x155,0x1f]),
(13,#[0x1fff,0x6fe,0x15f6,0x137e,0x1d9e,0x1ef4,0x1d7c,0xfae,0xbde,0x1e6e,0x1fb2,0x1bea,0x1fd8]),
(17,#[0x1ffff,0x1f61b,0xabcf,0x7f2d,0x17277,0x1daad,0x10efb,0x13cdd,0x9f97,0x1a7e5,0xecf3,0x17dc3,0xd56f,0x1b93b,0xd3f9,0x1cf55,0x161bf]),
(19,#[0x7ffff,0x4385e,0x211fc,0x7524a,0x1d570,0x2cd2a,0x6b264,0xd396,0x13f22,0x72718,0x18e4e,0x44fc8,0x69cb0,0x264d6,0x54b34,0xeab8,0x524ae,0x3f884,0x7a1c2]),
(23,#[0x1,0x411f6e,0x751656,0x14a6de,0x3e3316,0x46ceb4,0x1671dc,0x3bd582,0xfa91e,0x6553d8,0x746db0,0x5e9ec0,0x3797a,0xdb62e,0x1bcaa6,0x7895f0,0x41abdc,0x3b8e68,0x2d7362,0x68cc7c,0x7b6528,0x6a68ae,0x76f882]),
(29,#[0x1,0xf8e7dfc,0x17fb57f0,0x13f6fed2,0x19bfff28,0x1e38dfde,0x1d7ef9a6,0x1cbbfd5a,0x1f5f2eea,0xe677dbe,0x1bf57b56,0xfe9e3fa,0x1fc9eeb6,0xddecfdc,0x1fd33b6e,0x1db732fe,0xefcdeec,0x1b5de4fe,0x17f1e5fc,0x1ab7abf6,0x1f6fb99c,0x15dd3ebe,0x16aff74e,0x1967dfae,0x1efec71e,0x53fff66,0x12dfdbf2,0x3fab7fa,0xfef9c7c]),
(31,#[0x1,0x726d2a3c,0x2e4c2df2,0x1ec2b356,0xcf975a4,0x1737d40e,0x47adb11c,0x71bac616,0x15b1ee92,0x95d71f8,0x533a0a7e,0x3bf87244,0x652b89f2,0x47eec1a8,0x7a168b9c,0x60d36e6a,0x5676cb06,0x39d1685e,0x158377e2,0x4f91d4a6,0x224e1fdc,0x7e505cca,0x1f8eba90,0x49778da8,0x68635d8e,0x388db5e2,0x702bece8,0x25ae9f30,0x6acd4378,0x4fb43274,0x3c54b64e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10193 basis (-1257) (-1194)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10193 basis (-1193) (-1130)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10193 basis (-1129) (-1066)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10193 basis (-1065) (-1002)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10193 basis (-1001) (-938)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10193 basis (-937) (-874)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10193 basis (-873) (-810)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10193 basis (-809) (-746)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10193 basis (-745) (-682)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10193 basis (-681) (-618)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10193 basis (-617) (-554)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10193 basis (-553) (-490)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10193 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10193 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10193 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10193 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10193 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10193 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10193 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10193 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10193 basis 23 86=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10193 basis 87 150=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10193 basis 151 214=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10193 basis 215 278=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10193 basis 279 342=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10193 basis 343 406=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10193 basis 407 470=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10193 basis 471 509=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10193x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10193 1029089 496768705439=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1257)) (u:=509) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-1194)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-1130)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-1066)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-1002)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-938)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-874)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-810)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-746)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-682)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-618)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-554)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-490)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-426)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-362)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-298)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-234)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤(-170)
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤(-106)
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤(-42)
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤22
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤86
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤150
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤214
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤278
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤342
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤406
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤470
  · exact zone_clear z26 (by omega) h26
  exact zone_clear z27 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
