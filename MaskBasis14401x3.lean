import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3773755,735424,725363,338939,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0xf,0x55,0x4d,0x33,0x2b,0x71]),
(11,#[0x1,0x31d,0x1f1,0x267,0x52b,0x693,0x497,0x54b,0x665,0xf9,0x38d]),
(13,#[0x1fff,0x17bc,0xdfa,0x1f56,0x17ce,0x1fc6,0x1bbc,0xf76,0x18fe,0x1cfa,0x1abe,0x17ec,0xf7a]),
(17,#[0x1,0x1147f,0x95dd,0xf24f,0x171d9,0x1b729,0x3ad7,0x14d97,0x1dbc1,0xf6f,0x1a6cb,0x1ad71,0x53b7,0x6e3b,0x1c93d,0xeea5,0x1f8a3]),
(19,#[0x1,0x5ab4c,0x738d8,0x547e2,0x2f1e8,0x6cd94,0x77606,0x6d456,0x1dee0,0x58d3c,0x3cb1a,0x77b8,0x6a2b6,0x606ee,0x29b36,0x178f4,0x47e2a,0x1b1ce,0x32d5a]),
(23,#[0x1,0x4fd0d2,0x20fba6,0x7c392c,0x4d44be,0x3558ea,0x6ba45a,0x1da8f8,0x30e774,0x13ef42,0x4a7666,0x33d91c,0x389bcc,0x666e52,0x42f7c8,0x2ee70c,0x1f15b8,0x5a25d6,0x571aac,0x7d22b2,0x349c3e,0x65df04,0x4b0bf2]),
(29,#[0x1,0x1fc797f2,0xbbfd5ae,0xfffd98a,0x133b6efe,0x1bfb4a7e,0x13ebeaee,0x1ed5b7ea,0x1c7c7f7c,0x13fb6bbc,0x1a6ebf7c,0x7bdfd8e,0x1c6ef67e,0x2ff6afe,0xfb7dcce,0x1ccefb7c,0x1fd5bfd0,0x1f9bdd8e,0x1c6fef78,0xfbf5d96,0xf75b7f2,0xfbf8f8e,0x15fb6ade,0x1dd5f5f2,0x1f94b7f6,0x1fddb732,0x1466fffc,0x1d6aff74,0x13fa78fe]),
(31,#[0x7fffffff,0x35a10577,0xa339d17,0x434794cb,0x41d90b1f,0x4a7d1661,0x611a706f,0x1a8a6dd1,0x2047a3d7,0x50b66639,0x219c3ea3,0x25636ab1,0x3d0216dd,0x16f1286d,0x16d9d189,0x7c8ea033,0x4c05713f,0x118b9b69,0x36148f69,0x3b6840bd,0xd56c6a5,0x457c3985,0x1c666d0b,0x6bc5e205,0xbb65159,0x760e5887,0x668be53,0x78d09b83,0x5329e2c3,0x68b9cc51,0x6ea085ad])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14401 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14401 basis (-326) (-263)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14401 basis (-262) (-199)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14401 basis (-198) (-135)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14401 basis (-134) (-71)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14401 basis (-70) (-7)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14401 basis (-6) 57=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14401 basis 58 121=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14401 basis 122 185=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14401 basis 186 249=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14401 basis 250 313=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14401 basis 314 321=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14401x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 14401 1728180 564552523326=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-326)) (u:=321) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-263)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-199)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-135)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-71)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-7)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤57
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤121
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤185
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤249
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤313
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
