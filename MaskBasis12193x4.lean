import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2838412,39653,634167,320201,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x1,0x1e,0x56,0x6c,0x36,0x6a,0x78]),
(11,#[0x7ff,0x351,0x1a3,0xa7,0x42d,0x383,0x41d,0x343,0x651,0x459,0xad]),
(13,#[0x1fff,0x1ec7,0x1ab7,0x5fb,0xf37,0xf79,0x15cf,0x1ceb,0x7bd,0x1b3d,0x17e9,0x1b57,0x18df]),
(17,#[0x1ffff,0x59cd,0x158f1,0x103d7,0xdda1,0xa657,0x1d117,0x1e331,0x16ca9,0x54db,0x331f,0x1a22f,0x1a995,0x16ed,0x1af03,0x3c6b,0xce69]),
(19,#[0x1,0x6d456,0x29b36,0x738d8,0x58d3c,0x47e2a,0x2f1e8,0x77b8,0x32d5a,0x77606,0x606ee,0x5ab4c,0x1dee0,0x178f4,0x547e2,0x3cb1a,0x1b1ce,0x6cd94,0x6a2b6]),
(23,#[0x1,0x694fd,0x107dd3,0x64b3e1,0x53512f,0x31d4d5,0x2d748b,0x28f83b,0x230e77,0x77a113,0x1a53b3,0x764719,0x18e26f,0x4dca59,0x4885ef,0x6e70c5,0x5c1f15,0x512eb5,0x2b2b8d,0x748acb,0x7cd27,0x4bbe09,0x3f2961]),
(29,#[0x1,0x289886c,0x62165a,0x100f8a50,0x114b164,0x16428702,0x84413aa,0x22f6042,0x5091c92,0x1e4d1010,0x8b58026,0x4704174,0x305c4c4,0xc3086e0,0x142032ac,0xd53010a,0x1d8430c,0x8c8e830,0xba08388,0x19006b44,0x2022c9e,0x124e2428,0x1081bd10,0x15720884,0x1038509a,0x9a34a20,0x2947c02,0x169a1180,0xd846450]),
(31,#[0x7fffffff,0x12d5691e,0x1649a376,0x21c23bdc,0x462d3596,0x115787aa,0xd47f158,0x7239c4e4,0x253949b6,0xb3417f4,0x4217666e,0x7e68382c,0x55a3316a,0xcfaf980,0x7a185e92,0x69f2c618,0x18634f96,0x497a185e,0x19f5f30,0x568cc5aa,0x341c167e,0x7666e842,0x2fe82cd0,0x6d929ca4,0x27239c4e,0x1a8fe2b0,0x55e1ea88,0x69acb462,0x3bdc4384,0x6ec59268,0x7896ab48])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-28) 35=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis 36 99=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis 100 163=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis 164 227=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis 228 291=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis 292 355=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis 356 419=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis 420 463=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x4 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1404534142374=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-28)) (u:=463) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤35
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤99
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤163
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤227
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤291
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤355
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤419
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
