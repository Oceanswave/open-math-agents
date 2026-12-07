import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1838077,837122,493309,111764,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x12,0xc,0xc,0x12]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x1,0x38e,0xfc,0x66c,0x55a,0x4b6,0x6d2,0x5aa,0x366,0x3f0,0x71c]),
(13,#[0x1fff,0x1e73,0x1fa5,0x14bf,0xebb,0x19f9,0xdd7,0x1aed,0x7e7,0x175d,0x1f4b,0x97f,0x139f]),
(17,#[0x1ffff,0x1f61b,0xabcf,0x7f2d,0x17277,0x1daad,0x10efb,0x13cdd,0x9f97,0x1a7e5,0xecf3,0x17dc3,0xd56f,0x1b93b,0xd3f9,0x1cf55,0x161bf]),
(19,#[0x1,0x79417,0x2a937,0x33cc9,0x18d9d,0x4563b,0xf0eb,0x277a1,0x1695b,0x66e07,0x60767,0x5a969,0x5ee5,0x570f1,0x5c6a3,0x39b19,0x133cd,0x6c955,0x6829f]),
(23,#[0x7fffff,0x73a231,0x2e0f89,0x53d035,0x5de841,0x5d2945,0x220fb3,0x533235,0x62b2a9,0x58f065,0x63b219,0x20b2bb,0x5d4d05,0x184dc7,0x260f1b,0x154d47,0x2c4ccb,0x4df045,0x2294bb,0x217bb,0x2c0bcb,0x11f075,0xc45cf]),
(29,#[0x1,0xa101956,0x3611914,0x18610dc,0x169a118,0x4182e26,0x10a51f0,0x1d08e082,0x409a34a,0x2645ac0,0x4d40e14,0x43c9a2,0x11095720,0x1c922848,0x1e884206,0x1810845e,0x485124e,0x13aa422,0x1164f080,0xa1c0ac8,0xd68990,0x14b16408,0x1041c42e,0x3e29420,0x191d0608,0x62165a0,0xec21860,0xa2621b0,0x1aa60214]),
(31,#[0x7fffffff,0x5a0b94f1,0x6398558b,0x547ef021,0x391bc2c5,0x669d2817,0x77202ea9,0x155c1f19,0x5a86529b,0x34d1c933,0x2c6883b7,0x29b6a513,0x2e7e4c41,0x60e5865b,0x37723e1,0x368331cd,0x338cc16d,0x7c4eec1,0x5a61a707,0x2327e75,0x48a56d95,0x6dc11635,0x4c938b2d,0x594a615b,0x18f83aa9,0x157404ef,0x6814b967,0x2343d89d,0x40f7e2b,0x51aa19c7,0xf29d05b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10001 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10001 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10001 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10001 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10001 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10001 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10001 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10001 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10001 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10001 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10001 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10001 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10001 basis 1281 1344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10001 basis 1345 1408=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10001 basis 1409 1472=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10001 basis 1473 1536=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10001 basis 1537 1600=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10001 basis 1601 1664=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10001 basis 1665 1728=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10001 basis 1729 1763=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 621486648519=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1763) (by decide) (by decide)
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
  by_cases h19 : n≤1280
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤1344
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤1408
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤1472
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤1536
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤1600
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤1664
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤1728
  · exact zone_clear z26 (by omega) h26
  exact zone_clear z27 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
