import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1190530,416899,1010293,273709,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x1,0x38d,0xf9,0x665,0x54b,0x497,0x693,0x52b,0x267,0x1f1,0x31d]),
(13,#[0x1fff,0x1210,0x920,0x1402,0x608,0x1c0,0x884,0x844,0xe0,0x418,0x100a,0x124,0x212]),
(17,#[0x1ffff,0xc5f4,0x17d18,0xb9d2,0x18be8,0x125ce,0x173a4,0xe92e,0x1f462,0x118be,0x1d25c,0x973a,0x1ce92,0x5f46,0x12e74,0x62fa,0xbe8c]),
(19,#[0x7ffff,0x978b,0x54867,0x20bad,0x2361d,0x590ad,0x5c459,0x42dc5,0x481f3,0xe365,0x26c71,0x4f813,0x23b43,0x1a23b,0x3509b,0x386c5,0x35d05,0x6612b,0x51e91]),
(23,#[0x1,0x1b3dc1,0x53da0b,0x256ca7,0x660ae7,0xb5b99,0x58663d,0x5c851f,0x6c7c15,0x2b85cd,0x45cb63,0x1ea16d,0x368579,0x46d3a3,0x33a1d5,0x283e37,0x78a13b,0x3c661b,0x19dad1,0x675067,0x6536a5,0x505bcb,0x3bcd9]),
(29,#[0x1fffffff,0x2834454,0x10321138,0x4e3842,0x9012d60,0x18701602,0x54092a4,0x1201780a,0x6591408,0x12440598,0xb14a804,0xe0e304,0x18cc412,0x4944360,0x1d60004c,0xc8001ae,0x1b08a48,0x1208cc60,0x831c1c0,0x8054a34,0x6680892,0x40a2698,0x1407a012,0x95240a8,0x101a0386,0x1ad2024,0x10871c80,0x7221302,0xa88b050]),
(31,#[0x7fffffff,0x37cea308,0x4e2fa0e8,0xfd16790,0x64a85cea,0x18e3e24e,0x14bfe302,0x6e323646,0x3970dcc4,0x692b3d90,0x5684b85e,0x2e8916e6,0x56258aae,0x5192cbb4,0x2dbc1a1c,0x85e4bda,0x5bd27a10,0x38583db4,0x2dd3498a,0x7551a46a,0x67689174,0x7a1d216a,0x9bcd496,0x233b0e9c,0x626c4c76,0x40c7fd28,0x7247c718,0x573a1526,0x9e68bf0,0x1705f472,0x10c573ec])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-419) (-356)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-355) (-292)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-291) (-228)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-227) (-164)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-163) (-100)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-99) (-36)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis (-35) 28=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis 29 92=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis 93 156=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis 157 220=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis 221 284=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis 285 348=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis 349 412=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 413 476=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis 477 540=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis 541 604=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 605 668=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 669 732=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 733 796=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10961 basis 797 860=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10961 basis 861 924=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10961 basis 925 988=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10961 basis 989 1017=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 269740113206=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-419)) (u:=1017) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-356)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-292)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-228)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-164)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-100)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-36)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤28
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤92
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤156
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤220
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤284
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤348
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤412
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤476
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤540
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤604
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤668
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤732
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤796
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤860
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤924
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤988
  · exact zone_clear z21 (by omega) h21
  exact zone_clear z22 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
