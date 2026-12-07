import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1412098,303395,764011,84665,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x7f,0x54,0x32,0x70,0xe,0x4c,0x2a]),
(11,#[0x1,0x74c,0x2f2,0x3e4,0x58e,0x5d2,0x4ba,0x71a,0x27c,0x4f4,0x32e]),
(13,#[0x1fff,0x1820,0xe00,0x484,0x2a0,0x1108,0x92,0x1240,0x422,0x150,0x848,0x1c,0x106]),
(17,#[0x1,0x8ff1,0x1752b,0x1bc93,0x18ecd,0x129db,0xe3ad,0x9b2f,0xf07b,0x1783d,0x1d365,0xd71d,0x16e53,0xcdc7,0x124f7,0x152bb,0x3fc5]),
(19,#[0x1,0x26eaa,0x4c6ce,0xeb1e,0x65a56,0x3b3e0,0x50bdc,0x1a8ee,0x6933c,0x53fa,0x5fca0,0x3cc96,0x77158,0x3bd0a,0x7cdc,0x6a5a6,0x78d70,0x73632,0x55764]),
(23,#[0x7fffff,0x4e4355,0x25b931,0x1c1973,0x49278b,0x77048b,0x43b507,0xf4c71,0x35c24d,0x4fd0b,0x3a6a45,0x79508d,0x310a9f,0x22565d,0x50bf21,0x3243ad,0xe32f1,0x60adc3,0x5120ef,0x51e493,0x4e9839,0xc9da5,0x2ac273]),
(29,#[0x1,0x1109572,0x1191d06,0x105d08e,0x1590a1c,0x2322836,0x110840de,0x1d8430c0,0x4c8b58,0x22962c8,0x4602d34,0x493890a,0x18085354,0x10f26880,0xf8a5080,0x42947c,0x4593c2,0xab28406,0x14247248,0xb2d0188,0x4d1a510,0x6b44c80,0xc3086e,0x1ec08422,0x1b051310,0xe1426a0,0x1c42e820,0x182e2620,0x13aa4220]),
(31,#[0x7fffffff,0xdafc518,0x50b389ea,0x459b5e82,0x6241de4e,0x18dcbb44,0x3176c28e,0x1ea8336c,0x795c3056,0x7c330cac,0x47c5b2b0,0x44a774a6,0x5a066a7c,0x5a720f54,0x7ad9cd0,0x2dcc41f4,0x2f8233b4,0xb39b5e0,0x2af04e5a,0x3e56605a,0x652ee522,0xd4da3e2,0x3530cc3e,0x6a0c3a9e,0x36cc1578,0x71436e8c,0x22dd3b18,0x727b8246,0x417ad9a2,0x5791cd0a,0x18a3f5b0])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10337 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10337 basis (-364) (-301)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10337 basis (-300) (-237)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10337 basis (-236) (-173)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10337 basis (-172) (-109)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10337 basis (-108) (-45)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10337 basis (-44) 19=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10337 basis 20 83=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10337 basis 84 147=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10337 basis 148 211=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10337 basis 212 275=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10337 basis 276 339=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10337 basis 340 403=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10337 basis 404 467=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10337 basis 468 531=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10337 basis 532 595=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10337 basis 596 659=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10337 basis 660 723=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10337 basis 724 787=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10337 basis 788 851=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10337 basis 852 915=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10337 basis 916 916=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10337x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10337 1050973 982969035536=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-364)) (u:=916) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-301)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-237)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-173)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-109)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-45)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤19
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤83
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤147
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤211
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤275
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤339
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤403
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤467
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤531
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤595
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤659
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤723
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤787
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤851
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤915
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
