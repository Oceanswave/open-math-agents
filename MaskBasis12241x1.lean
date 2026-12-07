import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1468325,543722,1129067,324393,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x1,0x6b1,0x789,0x533,0x2e9,0x24f,0x725,0x175,0x4cb,0x11f,0xd7]),
(13,#[0x1,0x548,0x10c8,0xa30,0x1842,0x816,0x720,0x138,0x1a04,0x1086,0x314,0x4c2,0x4a8]),
(17,#[0x1ffff,0x16ca9,0xce69,0x1e331,0x3c6b,0x1d117,0x1af03,0xa657,0x16ed,0xdda1,0x1a995,0x103d7,0x1a22f,0x158f1,0x331f,0x59cd,0x54db]),
(19,#[0x1,0x42f72,0x7158e,0x5d92a,0x3e076,0x259e6,0x32e6c,0x5b2d2,0xbf94,0x3c6b8,0x1d63c,0x29fd0,0x4b4da,0x3674c,0x679a4,0x6e07c,0x549ba,0x71a8e,0x4ef42]),
(23,#[0x7fffff,0x667065,0x283c3b,0x1fa161,0x58854f,0x2d6487,0x3be89,0x49da51,0x3390d5,0x45c927,0x18e23d,0x53522b,0x544acb,0x3c4719,0x6493a3,0x2b09cd,0xa5b93,0x117dc1,0x6126b5,0x72a11b,0x685f9,0x5c3c15,0x260e67]),
(29,#[0x1,0x1bbfa676,0xe3e3fbe,0x1ecfdc6e,0x7f56ff4,0x1b7f27ba,0x1bf296fe,0x13c7f4fe,0x14fffd98,0x16dfabda,0xe3defec,0x1df6f9cc,0xb3efd76,0x15f5f2ee,0x1d3ad5fe,0x1fead72e,0x1dd3ebea,0x1bafdf34,0xce7dbee,0xdfdef1c,0x16f57eda,0x66fffca,0x1fcbf8f2,0x1fda53f6,0x17793fb6,0xbfdabf8,0x1d8efcde,0x1f7f1f1c,0x1b997f76]),
(31,#[0x7fffffff,0x56f829e0,0x2669fe80,0x3565a196,0x5d7c6882,0x474312de,0x4e236936,0x6b958e50,0x36e26aa4,0x3e3555a,0x212e715e,0x3f98c0b8,0x34e90d1e,0x729dd888,0x68de9322,0x18373678,0x1e6cec18,0x44c97b16,0x111bb94e,0x78b0972c,0x1d0319fc,0x7a8e7484,0x5aaac7c0,0x2556476c,0xa71a9d6,0x6c96c472,0x7b48c2e2,0x41163eba,0x6985a6ac,0x17f9664,0x7941f6a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12241 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12241 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12241 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12241 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12241 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12241 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12241 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12241 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12241 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12241 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12241 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12241 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12241 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12241 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12241 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12241 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12241 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12241 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12241 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 12241 basis 1153 1208=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12241x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 12241 1354332 777619583244=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1208) (by decide) (by decide)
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
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
