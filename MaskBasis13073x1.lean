import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1644879,1041008,1066095,461689,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x7ff,0x6c2,0x28e,0x5a8,0xdc,0x166,0x668,0x3b0,0x15a,0x714,0x436]),
(13,#[0x1fff,0x490,0x182,0x1110,0xe,0xa80,0x908,0x424,0x54,0x1c00,0x222,0x1060,0x248]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x1a8ee,0x7cdc,0x4c6ce,0x53fa,0x78d70,0x65a56,0x3cc96,0x55764,0x50bdc,0x3bd0a,0x26eaa,0x6933c,0x6a5a6,0xeb1e,0x5fca0,0x73632,0x3b3e0,0x77158]),
(23,#[0x1,0x33a1d5,0xb5b99,0x675067,0x45cb63,0x1b3dc1,0x283e37,0x58663d,0x6536a5,0x1ea16d,0x53da0b,0x78a13b,0x5c851f,0x505bcb,0x368579,0x256ca7,0x3c661b,0x6c7c15,0x3bcd9,0x46d3a3,0x660ae7,0x19dad1,0x2b85cd]),
(29,#[0x1,0xd908384,0x28f4812,0x9b14844,0x106203ac,0x100b6c50,0x124a3818,0x995c120,0x805e470,0x8c6874,0x1c501328,0x27a108a,0xd608360,0x146a021a,0x120b0c8a,0x144c3412,0x1610158a,0x1b041ac,0x14421790,0x532028e,0xb858c40,0x389e804,0x120ea64,0x6071492,0x28db402,0xd701182,0x884a364,0x1204bc50,0x870426c]),
(31,#[0x7fffffff,0x72c91953,0x2b49b187,0x174630bd,0x4d8b6097,0x65770227,0x72a6579,0x535a8ec1,0x34a2c19f,0xf1b771,0x28262e3f,0x3eb02b31,0x143b1dc9,0x40fda8a3,0x625e7289,0x3a93845b,0x5a21c95d,0x114e7a47,0x4515bf03,0x13b8dc29,0xcd40d7d,0x7c746415,0xeed8f01,0x7983452d,0x3715acb,0x1ea654e1,0x6440eea7,0x6906d1b3,0x3d0c62e9,0x618d92d5,0x4a98934f])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13073 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13073 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13073 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13073 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13073 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 13073 basis 1217 1250=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 925251081205=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1250) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤64
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤128
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤192
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤256
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤320
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤384
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤448
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤512
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤576
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤640
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤704
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤768
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤832
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤896
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤960
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤1024
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤1088
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤1152
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤1216
  · exact zone_clear z18 (by omega) h18
  exact zone_clear z19 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
