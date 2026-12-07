import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1464817,745415,1189698,371977,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x1,0x66,0x3c,0x5a,0x5a,0x3c,0x66]),
(11,#[0x1,0x355,0x1b3,0xe7,0x52d,0x783,0x41f,0x34b,0x671,0x4d9,0x2ad]),
(13,#[0x1,0x138,0x548,0x1a04,0x10c8,0x1086,0xa30,0x314,0x1842,0x4c2,0x816,0x4a8,0x720]),
(17,#[0x1,0xcfbe,0x16d7e,0x1bfd8,0x19f7c,0x18dfe,0x1f3ea,0xfabe,0x1b5fa,0x17eb6,0x1f57c,0x15f3e,0x1fec6,0xfbe6,0x6ff6,0x1fada,0x1f7cc]),
(19,#[0x7ffff,0x4b513,0x309a7,0x318ab,0x1e41d,0x4512f,0xe46d,0x4b781,0x2bd3,0x2e60d,0x30675,0x4bd41,0x1ed3,0x36271,0x748a3,0x38279,0x5518d,0x6590d,0x48ad3]),
(23,#[0x1,0x676e6,0x147c3e,0x2da1f8,0x52257e,0x6954b6,0x9f7c8,0x4ad8da,0x331d5c,0x679b06,0x38c736,0x574ba8,0x15d2ea,0x6ce31c,0x60d9e6,0x3ab8cc,0x5b1b52,0x13ef90,0x6d2a96,0x7ea44a,0x1f85b4,0x7c3e28,0x676e60]),
(29,#[0x1fffffff,0x3ad7bfc,0x156f77d8,0x1b2efef0,0x1d9df3e8,0x16559fde,0x1f7c77a2,0x1ebb6c76,0x1f8f5eca,0x1ee7f4b2,0x9f5d9de,0x1d69d37e,0x1fbdee84,0xdd29ff6,0x1ef23f3c,0xf3f13de,0x1bfe52ec,0x85def7e,0x1fb2e5ae,0x1ee6ebe4,0x134bf9de,0x14debc7e,0x1b8db75e,0x117b8fbe,0x1efe6a9a,0x5f3ee6e,0x3dfdd36,0x6fbbdaa,0xff7ad70]),
(31,#[0x1,0x471f8e2a,0x607e06ee,0x7c93e60c,0x28147efc,0x1f8ce0e6,0x7eb4825a,0xd39b396,0x1dd45770,0x7a5b4bc0,0x56aad4b4,0x19b31cce,0x6aac9b64,0x514eb35c,0x45a74b96,0x4ededc8,0x13b7b720,0x69d2e5a2,0x3acd728a,0x26d93556,0x7338cd98,0x2d2b556a,0x3d2da5e,0xeea2bb8,0x69cd9cb0,0x5a412d7e,0x670731f8,0x3f7e2814,0x3067c93e,0x77607e06,0x5471f8e2])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12641 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12641 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12641 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12641 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12641 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12641 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12641 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12641 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12641 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12641 basis 23 86=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12641 basis 87 150=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12641 basis 151 214=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12641 basis 215 278=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12641 basis 279 342=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12641 basis 343 406=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12641 basis 407 470=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12641 basis 471 534=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12641 basis 535 598=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12641 basis 599 662=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 12641 basis 663 726=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 12641 basis 727 780=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12641x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12641 1421255 880119325281=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-489)) (u:=780) (by decide) (by decide)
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
  exact zone_clear z19 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
