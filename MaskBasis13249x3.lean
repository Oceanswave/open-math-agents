import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2179313,539151,1007438,241405,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x1b3,0x52d,0x41f,0x671,0x2ad,0x355,0xe7,0x783,0x34b,0x4d9]),
(13,#[0x1fff,0xe,0x54,0x248,0x1110,0x424,0x1060,0x182,0x908,0x222,0x490,0xa80,0x1c00]),
(17,#[0x1,0x17ccf,0xdafd,0x1637f,0x7df3,0x1f637,0x19f57,0x1e7d5,0x15fad,0xd7eb,0xaf9f,0x1abe7,0x1b1bf,0x13ef9,0x1fb1b,0xfd6d,0x1ccfb]),
(19,#[0x1,0xa77a,0x51dc6,0x49baa,0x3703e,0x499e6,0x74c6c,0x5a6d4,0xa7f4,0x3c3ac,0x35c3c,0x2fe50,0x2b65a,0x3632e,0x67992,0x7c0ec,0x55d92,0x63b8a,0x5ee50]),
(23,#[0x7fffff,0x370ec4,0x5e7a10,0x2645f4,0x66a92a,0x613f90,0x197d30,0x1a4b1e,0x692ccc,0x2e91e2,0x7d430a,0x54e1ca,0x53872a,0x50c2be,0x478974,0x333496,0x78d258,0xcbe98,0x9fc86,0x549566,0x2fa264,0x85e7a,0x2370ec]),
(29,#[0x1fffffff,0x271c210,0x1024a90a,0x80b3124,0xc4120c6,0xd73200,0x7010638,0x13040a26,0x680d01c,0x11c884c0,0x50688a8,0x1012d604,0xbc0548,0x12a01162,0x86c0494,0xa480d84,0x11a20152,0x4a80f40,0x81ad202,0x5445828,0xc844e2,0xe02c058,0x19140832,0x7182038,0x133ac0,0x18c1208c,0x9233404,0x14254902,0x210e390]),
(31,#[0x1,0x79cb069c,0x2a96e1da,0x5e7a16d0,0x5c89d36c,0xcffcc14,0x23bc7b88,0x552e674a,0x73a594d2,0x7c7d3032,0x50f0abba,0x22f7a266,0x1d4fcae0,0x65f405f4,0x363718ec,0x649b58d6,0x6b1ad926,0x3718ec6c,0x2fa02fa6,0x753f2b8,0x6645ef44,0x5dd50f0a,0x4c0cbe3e,0x4b29a5ce,0x52e674aa,0x11de3dc4,0x2833ff30,0x36cb913a,0xb685e7a,0x5b876954,0x3960d39e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13249 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13249 basis (-307) (-244)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13249 basis (-243) (-180)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13249 basis (-179) (-116)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13249 basis (-115) (-52)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13249 basis (-51) 12=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13249 basis 13 76=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13249 basis 77 140=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13249 basis 141 204=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13249 basis 205 268=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13249 basis 269 332=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13249 basis 333 396=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13249 basis 397 460=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13249 basis 461 524=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13249 basis 525 574=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13249x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 13249 1525016 1841109564986=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-307)) (u:=574) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-244)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-180)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-116)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-52)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤12
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤76
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤140
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤204
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤268
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤332
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤396
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤460
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤524
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
