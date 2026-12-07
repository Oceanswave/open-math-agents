import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2091973,127393,470502,315715,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x7f,0x64,0x38,0x52,0x4a,0x1c,0x26]),
(11,#[0x1,0x6b8,0x7c8,0x732,0x2ea,0x25e,0x7a4,0x574,0x4ce,0x13e,0x1d6]),
(13,#[0x1fff,0x2a,0x444,0x20c,0x1090,0x1024,0x70,0x380,0x902,0x242,0xc10,0x888,0x1500]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x6e351,0x79b81,0x531b3,0x7e829,0x46b87,0x365a5,0x49679,0x2aec9,0x3942f,0x7429d,0x13755,0x1e693,0x25a6d,0x61d63,0x1417f,0x4d8cb,0x1d9f,0xac77]),
(23,#[0x1,0x70e83b,0x6a05ed,0x5bd609,0x39dc51,0x1ca367,0x368ae3,0x6133e5,0x5a93a3,0x586ab5,0x7b49d,0x213e73,0x4e7c85,0x392de1,0x2d561b,0x45c95b,0x27cc87,0x47516d,0x66c539,0xa3b9d,0x106bdb,0x37a057,0x5c170f]),
(29,#[0x1fffffff,0x1ae3f3b6,0x1f27e53e,0xdebbde8,0x1eb925fe,0x1bdf1ee4,0x7dbf66a,0x1e55cafe,0xeb37f5c,0x11fdcfb2,0xb7edeb8,0x1c7dfe86,0x15be9e6e,0x7a73bfa,0x1ae4ddde,0x1eeec9d6,0x17f73978,0x1d9e5f6a,0x185fef8e,0x75edfb4,0x137cefe2,0xebfb35c,0x1fd4ea9e,0x159bf6f8,0x9de3ef6,0x1fe9275e,0x5ef75ec,0x1f29f93e,0x1b73f1d6]),
(31,#[0x1,0x72af31c2,0x2f09d8ae,0x17f621aa,0x59ea44d6,0x74e5123e,0x62bee6c,0x27de0ec4,0x3292f99c,0x21f1a79a,0x2b24ad76,0x2cb8db32,0x547c1cda,0x62d7e832,0x87ef2b8,0x1ac392fa,0x5f49c358,0x1d4f7e10,0x4c17eb46,0x5b383e2a,0x4cdb1d34,0x6eb524d4,0x59e58f84,0x399f494c,0x23707be4,0x3677d460,0x7c48a72e,0x6b22579a,0x55846fe8,0x751b90f4,0x438cf54e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10081 basis (-164) (-101)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10081 basis (-100) (-37)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10081 basis (-36) 27=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10081 basis 28 91=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10081 basis 92 155=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10081 basis 156 219=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10081 basis 220 283=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10081 basis 284 347=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10081 basis 348 411=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10081 basis 412 475=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10081 basis 476 539=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10081 basis 540 603=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10081 basis 604 608=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10081x6 : slope [16,3,5,7,11,13,17,19,23,29,31] 10081 1012174 466787756193=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-164)) (u:=608) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-101)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-37)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤27
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤91
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤155
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤219
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤283
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤347
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤411
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤475
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤539
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤603
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
