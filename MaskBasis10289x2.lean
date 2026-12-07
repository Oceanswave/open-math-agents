import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1382743,1029093,584177,273506,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x18,0xa,0x14,0x6]),
(7,#[0x7f,0x4c,0x70,0x54,0x2a,0xe,0x32]),
(11,#[0x7ff,0x4b4,0x718,0x552,0x3e0,0x64c,0x326,0x7c,0x4aa,0x18e,0x2d2]),
(13,#[0x1,0x5a,0x1144,0x1228,0x1818,0xb4,0xc60,0x18c,0xb40,0x606,0x512,0x8a2,0x1680]),
(17,#[0x1,0x171d9,0x1dbc1,0x53b7,0x1f8a3,0xf24f,0x14d97,0x1ad71,0xeea5,0x95dd,0x3ad7,0x1a6cb,0x1c93d,0x1147f,0x1b729,0xf6f,0x6e3b]),
(19,#[0x7ffff,0x6823b,0x68d45,0x1b389,0x3981b,0x4c2e3,0x568e1,0x116e5,0xa96d,0x207a7,0x65e05,0x36951,0x27689,0x716b,0x47433,0x5819d,0x11cd9,0x22b17,0x5c417]),
(23,#[0x7fffff,0x1c64c7,0x12f03d,0x2d49c9,0x20dfb,0x2815bb,0x49f261,0x4c48cf,0x515d45,0x2e0f07,0x19c547,0x556925,0x2496ab,0x62a399,0x60f075,0x22ba8b,0x731233,0x64f93,0x5da815,0x5fb041,0x1392b5,0x3c0f49,0x632639]),
(29,#[0x1,0x10a94a84,0x18466218,0x1c282870,0x1e0481e0,0x15451540,0xec03700,0x25b4824,0xaa15482,0x14949430,0x9999088,0x106c1264,0x7b78000,0xc019332,0x10608e38,0x71c4182,0x1332600c,0x7b78,0x9920d82,0x4426664,0x30a4a4a,0x104aa154,0x904b690,0x3b00dc,0xaa28aa,0x1e0481e,0x385050e,0x6119886,0x854a542]),
(31,#[0x1,0x5676cb06,0x726d2a3c,0x39d1685e,0x2e4c2df2,0x158377e2,0x1ec2b356,0x4f91d4a6,0xcf975a4,0x224e1fdc,0x1737d40e,0x7e505cca,0x47adb11c,0x1f8eba90,0x71bac616,0x49778da8,0x15b1ee92,0x68635d8e,0x95d71f8,0x388db5e2,0x533a0a7e,0x702bece8,0x3bf87244,0x25ae9f30,0x652b89f2,0x6acd4378,0x47eec1a8,0x4fb43274,0x7a168b9c,0x3c54b64e,0x60d36e6a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10289 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10289 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10289 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10289 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10289 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10289 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10289 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10289 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10289 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10289 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10289 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10289 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10289 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10289 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10289 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10289 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10289 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10289 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10289 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10289 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10289 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10289 basis 1281 1344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10289 basis 1345 1408=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10289 basis 1409 1472=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10289 basis 1473 1536=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10289 basis 1537 1600=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10289 basis 1601 1664=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10289 basis 1665 1728=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10289 basis 1729 1792=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z28 : zone data 10289 basis 1793 1856=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z29 : zone data 10289 basis 1857 1920=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z30 : zone data 10289 basis 1921 1963=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10289x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10289 1043661 658139207769=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1963) (by decide) (by decide)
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
  by_cases h27 : n≤1792
  · exact zone_clear z27 (by omega) h27
  by_cases h28 : n≤1856
  · exact zone_clear z28 (by omega) h28
  by_cases h29 : n≤1920
  · exact zone_clear z29 (by omega) h29
  exact zone_clear z30 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
