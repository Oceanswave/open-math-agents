import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1416881,670183,695899,57434,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xa,0x6,0x18,0x14]),
(7,#[0x1,0x56,0x36,0x78,0x1e,0x6c,0x6a]),
(11,#[0x1,0x27a,0x5c6,0x2ba,0x23e,0x33a,0x5cc,0x7c4,0x5d4,0x63a,0x5e4]),
(13,#[0x1fff,0x1024,0xc10,0x444,0x380,0x1500,0x1090,0x242,0x2a,0x70,0x888,0x20c,0x902]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x315c3,0x1f027,0x62c2d,0x2eb5,0x11a3d,0x284db,0x629b1,0x4459b,0x1ea43,0x42579,0x59a23,0xd947,0x5b215,0x3c589,0x2d741,0x34347,0x640f9,0x43a8d]),
(23,#[0x7fffff,0x11bd70,0x53178a,0x45f486,0x374a46,0x1a4bd4,0x3062be,0x58b526,0x4e3a34,0x7921cc,0x47d930,0x3ea270,0xe457c,0xc9be2,0x33849e,0x2c5c72,0x64ad1a,0x7d460c,0x2bd258,0x6252ec,0x612fa2,0x51e8ca,0xebd88]),
(29,#[0x1fffffff,0x7f7acab,0x4faecef,0x27bcf3f,0x14d2fe77,0x1ee6e2f9,0x1075af7f,0x3bd17df,0x1dd69d37,0x194bb37f,0x1ea6f5e3,0x1fba6c3d,0xc55bddf,0x1b6c76f5,0x13f7bdd,0xef7bf21,0xbdb8db7,0x1eef6a8d,0xf0d977f,0x11ebd95f,0x1fb374a7,0x1b2e5aef,0x1efa2f71,0x1fbd6b83,0x7d1d9df,0x1b9fd2cb,0x1f3cf791,0x1dcdd7c9,0x154d7bf9]),
(31,#[0x7fffffff,0x745ce628,0x7e3426e0,0x7ec1cb10,0x2ebc5e20,0x162be1cc,0x7aeda102,0x69231736,0x19fc8ea0,0x1b4b7894,0x562958da,0x639a16cc,0x6e89a8a6,0x598653e8,0x29970d1e,0x5776b42,0x42d6eea0,0x78b0e994,0x17ca619a,0x65159176,0x336859c6,0x5b1a946a,0x291ed2d8,0x5713f98,0x6ce8c496,0x4085b75e,0x3387d468,0x47a3d74,0x8d3837e,0x7642c7e,0x14673a2e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10081 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10081 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10081 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10081 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10081 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10081 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10081 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10081 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10081 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10081 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10081 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10081 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10081 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10081 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10081 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10081 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10081 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10081 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10081 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10081 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10081 basis 1281 1344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10081 basis 1345 1408=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10081 basis 1409 1472=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10081 basis 1473 1536=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10081 basis 1537 1600=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10081 basis 1601 1664=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10081 basis 1665 1728=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10081 basis 1729 1767=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10081x15 : slope [16,3,5,7,11,13,17,19,23,29,31] 10081 1012174 966007149254=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1767) (by decide) (by decide)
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
