import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1294735,267994,793547,99302,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x1,0x47c,0x752,0x3d2,0x3a6,0x758,0x1ae,0x65c,0x4bc,0x4ae,0x3e2]),
(13,#[0x1fff,0xc10,0x380,0x1090,0x2a,0x888,0x902,0x1024,0x444,0x1500,0x242,0x70,0x20c]),
(17,#[0x1ffff,0xaf3d,0x1277b,0x1bee1,0x1974f,0x1cdd9,0xf6ab,0x5a7f,0x1b0df,0x1ec37,0x1f969,0x155bd,0x6ecf,0x1cba7,0x1df7,0x17b93,0xf3d5]),
(19,#[0x7ffff,0xd7d,0x1155b,0x4da61,0x13167,0x29c47,0x61e29,0x56217,0x134b5,0x7c191,0x983f,0x2d2c9,0x6846b,0x14787,0x62395,0x668c9,0x65b3,0x5aa89,0x3eb01]),
(23,#[0x7fffff,0x1f12b8,0x6ef42,0x20fb34,0x5538ac,0x71d90c,0x4d05ba,0x36983c,0x62665a,0x4bb452,0x6b02f2,0x22e78c,0x31e744,0x4f40d6,0x4a2dd2,0x5a6646,0x3c196c,0x5da0b2,0x309b8e,0x351caa,0x2cdf04,0x42f760,0x1d48f8]),
(29,#[0x1,0x1d7659f7,0x1bc9fdb5,0x7f4f1fd,0x1f7bc71b,0xf9c7c7f,0x15abfdd3,0x1dd8efcd,0x1abdab6f,0x337ffe5,0x17fa1fd5,0x174fafab,0x1ddb732f,0x1edf399d,0x1edfda53,0x1296fedf,0xe673edf,0x1d33b6ef,0x157d7cbb,0xafe17fb,0x9fffb31,0x1db56f57,0xcfdc6ef,0x12eff56b,0x1f8f8e7d,0x1638f7bf,0xfe3cbf9,0xb6fe4f7,0x1be69baf]),
(31,#[0x1,0x70d668f2,0x3e40f72c,0x32f4999c,0x5fbd2450,0x57f301b8,0x4b49eb70,0x75078cf4,0x26ba9ba2,0x23e072f6,0x222bef4a,0x7318ba3a,0x74cf3582,0x28bf70b8,0x6a72553a,0x3173b692,0x496dce8c,0x5caa4e56,0x1d0efd14,0x41acf32e,0x5c5d18ce,0x52f7d444,0x6f4e07c4,0x45d95d64,0x2f31e0ae,0xed792d2,0x1d80cfea,0xa24bdfa,0x39992f4c,0x34ef027c,0x4f166b0e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10177 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10177 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10177 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10177 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10177 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10177 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10177 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10177 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10177 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10177 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10177 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10177 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10177 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10177 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10177 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10177 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10177 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10177 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10177 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10177 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10177 basis 1217 1280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10177 basis 1281 1335=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10177x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10177 1026667 576146815721=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1335) (by decide) (by decide)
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
