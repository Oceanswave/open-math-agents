import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1509456,268729,1119783,297625,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x7ff,0x686,0x29c,0x568,0x1d8,0x466,0x662,0x1b8,0x16a,0x394,0x616]),
(13,#[0x1,0x2a4,0x432,0x146,0x584,0x1640,0x101c,0xe02,0x9a,0x868,0x18a0,0x1308,0x950]),
(17,#[0x1,0xd7eb,0x17ccf,0xaf9f,0xdafd,0x1abe7,0x1637f,0x1b1bf,0x7df3,0x13ef9,0x1f637,0x1fb1b,0x19f57,0xfd6d,0x1e7d5,0x1ccfb,0x15fad]),
(19,#[0x7ffff,0x4235e,0x711d4,0x5136a,0x3f130,0xcda6,0x73464,0x4d2d4,0x1afa0,0x78728,0x14e1e,0x5f58,0x2b4b2,0x262ce,0x65b30,0xc8fc,0x56c8a,0x2b88e,0x7ac42]),
(23,#[0x1,0x5a9e89,0x76c8c3,0x706eb1,0x6a78a5,0x45d359,0x7e4529,0x27a11f,0x68cc3b,0x3bd491,0x2533e3,0x635dd,0x3bac61,0x47cca5,0x92bdd,0x5c3317,0x7885e5,0x14a27f,0x1acba3,0x251e57,0xd760f,0x43136f,0x11795b]),
(29,#[0x1,0x41b0499,0x904b69,0x10781207,0x10471c41,0x870e141,0x904aa15,0x13321109,0x95090a9,0x1c0001ed,0x1601b803,0x28aa055,0x64c0193,0x108cc431,0x9292861,0x1852525,0x308cc43,0x12600c99,0xa815451,0x1007601b,0xde0000f,0x54242a5,0x4221333,0xa154825,0xa1c385,0x8e3883,0x18120783,0x5b48241,0x6483609]),
(31,#[0x7fffffff,0x16cc938b,0x432de0e5,0xde162b9,0x740a5cb3,0x3043e277,0x14a6ed43,0x4a7416c7,0x3b70458d,0x82b9f93,0x5e04351f,0x2e809de5,0x5671982d,0x7192ab83,0x219c7a35,0xa56d959,0x1a9b6a51,0x2c5e3985,0x41d5498f,0x34198e6b,0x27b90175,0x78ac207b,0x49f9d411,0x31a20edd,0x63682e53,0x42b76529,0x6e47c20d,0x4d3a502f,0x1d4687b1,0x2707b4c3,0x51c93369])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12097 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12097 basis (-201) (-138)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12097 basis (-137) (-74)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12097 basis (-73) (-10)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12097 basis (-9) 54=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12097 basis 55 118=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12097 basis 119 182=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12097 basis 183 246=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12097 basis 247 310=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12097 basis 311 374=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12097 basis 375 438=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12097 basis 439 502=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12097 basis 503 566=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12097 basis 567 630=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12097 basis 631 694=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12097 basis 695 758=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12097 basis 759 822=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12097 basis 823 838=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12097x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 12097 1330505 671053935574=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-201)) (u:=838) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-138)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-74)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-10)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤54
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤118
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤182
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤246
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤310
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤374
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤438
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤502
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤566
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤630
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤694
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤758
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤822
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
