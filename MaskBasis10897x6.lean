import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1166230,477427,824672,695819,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x1a,0xe,0x1c,0x16]),
(7,#[0x7f,0x32,0xe,0x2a,0x54,0x70,0x4c]),
(11,#[0x1,0x47c,0x752,0x3d2,0x3a6,0x758,0x1ae,0x65c,0x4bc,0x4ae,0x3e2]),
(13,#[0x1fff,0xb7d,0x1779,0x1ae7,0x1de9,0x14df,0x1e37,0x1b1f,0x1ecb,0x5ef,0x19d7,0x7bb,0xfb5]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x71c9a,0x2e16e,0x37e0c,0x19ed4,0x3d23a,0x4a2fa,0x23ba6,0x4793a,0x26f52,0x4af64,0x5c9e2,0x65dc4,0x5f452,0x5c4bc,0x2b798,0x307ec,0x76874,0x5938e]),
(23,#[0x7fffff,0xf12e9,0x4fe43,0x24ab35,0x5430af,0x61d88d,0x4d2599,0x3e9819,0x22645f,0x439553,0x6842f3,0x12c78d,0x31e349,0x4f4217,0x4aa9c3,0x7a2645,0x18197d,0x19a4b3,0x311b87,0x750c2b,0x2cd525,0x427f21,0x1748f1]),
(29,#[0x1fffffff,0x1861a082,0xe00e00e,0x4a90528,0x16a00056,0x1ce00e0,0x932648,0x2548294,0x8a23114,0x11188a22,0xad6a0,0x181c0c84,0x4161868,0x3213038,0x24c992,0x1264c900,0x7032130,0x5861a08,0x84c0e06,0x15ad400,0x11144622,0xa231144,0xa504a90,0x4993240,0x1c01ce0,0x1a80015a,0x5282548,0x1c01c01c,0x10416186]),
(31,#[0x1,0x22e73d0b,0xd59a86f,0x439223bf,0x44e236d7,0x31ee922b,0x240fc75d,0x66fa81c5,0x2534f91d,0x3930b7c9,0x4b06aced,0x1e2a5b27,0x583511fb,0x25ae9f3,0x6829fa99,0xed0c6bb,0x5d630b71,0x195f9417,0x4f975a41,0x5f88ac1b,0x64da5479,0x373560d3,0x13ed0c9d,0x389f2ca5,0x23815f67,0x3ae3f025,0x5449778d,0x6b6c4723,0x7dc449c3,0x76159ab1,0x50bce745])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis 23 86=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10897 basis 87 150=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10897 basis 151 214=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10897 basis 215 278=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10897 basis 279 342=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10897 basis 343 406=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10897 basis 407 470=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10897 basis 471 534=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10897 basis 535 598=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10897 basis 599 662=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10897 basis 663 726=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10897 basis 727 790=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10897 basis 791 844=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x6 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 990687343742=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-489)) (u:=844) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-426)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-362)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-298)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-234)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-170)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-106)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-42)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤22
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤86
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤150
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤214
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤278
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤342
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤406
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤470
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤534
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤598
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤662
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤726
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤790
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
