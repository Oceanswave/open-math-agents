import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1745257,595777,729927,72146,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x18,0xa,0x14,0x6]),
(7,#[0x1,0x6a,0x6c,0x1e,0x78,0x36,0x56]),
(11,#[0x7ff,0x554,0x332,0x1c6,0x5a4,0x7c0,0x3e,0x25a,0x638,0x4cc,0x2aa]),
(13,#[0x1,0x63,0x1405,0x2d,0x891,0x1031,0x451,0x289,0x303,0x245,0xd01,0x80b,0x1181]),
(17,#[0x1,0x17752,0x19b8e,0x75ae,0x1e0f6,0x17a6c,0x14edc,0x13de4,0xff14,0xa3fc,0x9ef2,0xedca,0xd97a,0x1bc1e,0x1d6b8,0x1c766,0x12bba]),
(19,#[0x1,0x3a636,0x4ad96,0xbdca,0x3499e,0x417f2,0x158ee,0x3e6e0,0x1e35c,0x64aae,0x75526,0x3ac78,0x767c,0x771a8,0x4fe82,0x7992c,0x53bd0,0x69b52,0x6c65c]),
(23,#[0x7fffff,0xc5d71,0x51b523,0xcbd83,0x33068f,0x32429f,0x51e08f,0xc9d63,0x1e4a55,0x612d8b,0xe4975,0x3f4245,0x2242fd,0x2e9271,0x51b487,0x2a5279,0x46b931,0x71078b,0x79424d,0x7160cd,0x41bd31,0x44ad8b,0xeba31]),
(29,#[0x1fffffff,0x17320006,0x8a82834,0x452406c,0x6422710,0x9046630,0x10809c70,0x1c0418e,0x4b58120,0x54a344,0x161c0580,0x12466808,0x9521502,0x144d3040,0x100bc054,0xa80f402,0x832c8a,0x102a12a4,0x4059892,0x680e1a,0x8b14a80,0x1206b48,0x1c6080e0,0x38e4042,0x3198824,0x2391098,0xd809288,0xb050544,0x1800133a]),
(31,#[0x1,0x4702bece,0x657e505c,0x5835676c,0x39223bf8,0x6d88e47a,0x36951e72,0x2d74f982,0xfc75d48,0x79ce8b42,0x7cb295c4,0x185b8dd6,0xb7c9726,0x350de356,0x5de36a24,0x560ddf88,0x11fbb06a,0x2456c7ba,0x6ac7b0ac,0x64e93ed0,0x6bb1da18,0x23a94d3e,0x42d1739e,0x12bae3f0,0x419f2eb4,0x4e78a96c,0x5e2711b6,0x1fdc449c,0x36e6ac1a,0x3a0a7ea6,0x737d40e2])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10961 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10961 basis 1281 1334=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x14 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 264871735988=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1334) (by decide) (by decide)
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
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
