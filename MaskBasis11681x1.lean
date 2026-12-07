import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3486797,1237923,399835,161302,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x7f,0x64,0x38,0x52,0x4a,0x1c,0x26]),
(11,#[0x1,0x4bc,0x758,0x752,0x3e2,0x65c,0x3a6,0x47c,0x4ae,0x1ae,0x3d2]),
(13,#[0x1,0x95,0x113,0x1141,0x10d,0x681,0x1809,0x407,0x59,0xc21,0xa3,0x1221,0xa41]),
(17,#[0x1ffff,0x2fa3,0x1462f,0x1a4b9,0x8c5f,0x14973,0xe749,0x92e7,0x317d,0xfa31,0x19d25,0x4b9d,0x13a4b,0x1e8c5,0x7497,0x1d18b,0x117d1]),
(19,#[0x1,0x54a2f,0x6265d,0x1c759,0x691d3,0x2e4f1,0x53b43,0x350cf,0x3d925,0x41fb1,0xdf83,0x249bd,0x730ad,0x42dcb,0xf275,0x4b897,0x1ae39,0x3a647,0x7452b]),
(23,#[0x7fffff,0x5707c4,0x377a10,0x3441f6,0x4e2b2a,0x671d90,0xb7534,0x1b4c1e,0x65ac4c,0x2ed14a,0x796b02,0x5cf188,0x118f3a,0x40d69e,0x528b74,0x3235a6,0x7832d8,0x2caed0,0x9b8e6,0x54d472,0x6f822c,0x85eec,0x23e0ea]),
(29,#[0x1fffffff,0x3114451,0x10381909,0xe7007,0x9412a41,0x703213,0x150002b5,0x13803803,0x64c9009,0x124024c9,0x504a905,0x82c30d,0x88c4511,0x10d04161,0xd6a0005,0x80015ad,0x1a082c3,0x2288c45,0xc30d041,0x8254829,0x4c90093,0x4024c99,0x10070073,0xb50002b,0x12130381,0x9520a5,0x18039c01,0x4260703,0x288a231]),
(31,#[0x7fffffff,0x12f430bd,0x708ef71,0x20e0b3f3,0x547f1581,0x3253949b,0x4d05fd05,0x70f54455,0x23316aab,0xb24d1bb,0x4b18634f,0x2b48f12d,0x75f30033,0x26b2d18b,0x3a10bb33,0x62727239,0x1c4e4e47,0x4cdd085d,0x518b4d65,0x4c00cfaf,0x348f12d5,0x72c618d3,0x5d8b24d1,0x55568cc5,0x2a22af0f,0x20bfa0b3,0x5929ca4d,0x1a8fe2b,0x4fcd0705,0xef710e1,0x3d0c2f49])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11681 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11681 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11681 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11681 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11681 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11681 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11681 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11681 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11681 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11681 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11681 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11681 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11681 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11681 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11681 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11681 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11681 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11681 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11681 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11681 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11681 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11681 basis 1281 1344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11681 basis 1345 1362=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11681x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11681 1262467 514730245855=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1362) (by decide) (by decide)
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
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
