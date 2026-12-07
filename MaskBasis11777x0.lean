import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2576500,326417,624913,71549,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x1,0x35,0x1b,0x63,0x47,0x59,0x2d]),
(11,#[0x7ff,0x155,0x133,0xc7,0x525,0x781,0x1f,0x24b,0x631,0x4c9,0x2a9]),
(13,#[0x1fff,0x19f9,0x1f4b,0x1fa5,0x1aed,0x139f,0xebb,0x175d,0x1e73,0xdd7,0x97f,0x14bf,0x7e7]),
(17,#[0x1ffff,0x118be,0xc5f4,0x1d25c,0x17d18,0x973a,0xb9d2,0x1ce92,0x18be8,0x5f46,0x125ce,0x12e74,0x173a4,0x62fa,0xe92e,0xbe8c,0x1f462]),
(19,#[0x1,0x1cf38,0x52f4a,0xdfb0,0x730ce,0x6b0d6,0x54f2a,0x7264e,0x2f0f4,0x2d9b4,0x2d9b4,0x2f0f4,0x7264e,0x54f2a,0x6b0d6,0x730ce,0xdfb0,0x52f4a,0x1cf38]),
(23,#[0x7fffff,0x25d472,0x1837a6,0x4eb18c,0x17c41e,0x3068f6,0x21e8da,0x18bae2,0x122bf4,0x712b62,0x4a553c,0x37ca12,0x4853ec,0x3caa52,0x46d48e,0x2fd448,0x475d18,0x5b1784,0x6f160c,0x7823e8,0x318d72,0x65ec18,0x4e2ba4]),
(29,#[0x1,0x1fc9eeb6,0x1efec71e,0x1cbbfd5a,0x1ab7abf6,0x17fb57f0,0x1fd33b6e,0x12dfdbf2,0xe677dbe,0x15dd3ebe,0x19bfff28,0xefcdeec,0xfef9c7c,0xfe9e3fa,0x1967dfae,0x1d7ef9a6,0x17f1e5fc,0xf8e7dfc,0xddecfdc,0x53fff66,0x1f5f2eea,0x1f6fb99c,0x13f6fed2,0x1db732fe,0x3fab7fa,0x1bf57b56,0x16aff74e,0x1e38dfde,0x1b5de4fe]),
(31,#[0x1,0x74034cdf,0x3a70515f,0x52771a4d,0x1b893b55,0x45bd8571,0x234c3a7b,0x1d2ecda1,0x7cf9193,0x38d62277,0x60339fa3,0x7072aa97,0xd4e35e5,0x3ced2171,0x52f34ca9,0x7587d483,0x412be1af,0x1532cf4b,0xe84b73d,0x27ac72b1,0x69554e0f,0x45f9cc07,0x6e446b1d,0x4989f3e1,0x5b374b9,0x5e5c32c5,0xea1bda3,0x2adc91d9,0x3258ee4b,0x7a8a0e5d,0x7b32c02f])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11777 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11777 basis (-264) (-201)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11777 basis (-200) (-137)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11777 basis (-136) (-73)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11777 basis (-72) (-9)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11777 basis (-8) 55=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11777 basis 56 119=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11777 basis 120 183=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11777 basis 184 247=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11777 basis 248 311=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11777 basis 312 375=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11777 basis 376 439=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11777 basis 440 503=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11777 basis 504 507=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11777x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 11777 1278062 1071421273227=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-264)) (u:=507) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-201)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-137)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-73)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-9)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤55
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤119
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤183
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤247
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤311
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤375
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤439
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤503
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
