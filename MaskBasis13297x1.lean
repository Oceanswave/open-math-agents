import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2131101,307187,985543,816290,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x1a,0xe,0x1c,0x16]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x1,0x647,0x297,0x1e9,0x19d,0x563,0x46b,0x399,0x179,0x695,0x627]),
(13,#[0x1,0xc60,0x1680,0xb4,0x8a2,0x1818,0x512,0x1228,0x606,0x1144,0xb40,0x5a,0x18c]),
(17,#[0x1ffff,0x1b0df,0xf3d5,0x5a7f,0x17b93,0xf6ab,0x1df7,0x1cdd9,0x1cba7,0x1974f,0x6ecf,0x1bee1,0x155bd,0x1277b,0x1f969,0xaf3d,0x1ec37]),
(19,#[0x1,0x3ee21,0x4ae8b,0xed93,0x648cf,0x633d1,0x14b8f,0x3a46b,0x2d25d,0x58bf,0x7d1a1,0x3a4b5,0x5625d,0x71d29,0xbcc7,0x73127,0x49b71,0x51753,0x477d]),
(23,#[0x1,0x4663e6,0x257c3c,0x3d817a,0x58277a,0x6f14a6,0xbb7c4,0x4b5cd8,0x37954c,0x46db0e,0x38ee16,0x595ba8,0x15da9a,0x68771c,0x70db62,0x32a9ec,0x1b3ad2,0x23edd0,0x6528f6,0x5ee41a,0x5e81bc,0x3c3ea4,0x67c662]),
(29,#[0x1fffffff,0x1e9e6ead,0x1ef64ef1,0x1ef2ae57,0x1af6fda1,0x1f29f7c9,0xef6b937,0x17bdd7b,0x1f73eca3,0xcd71d7f,0x1fbd724b,0xfee72f1,0x7e3adb7,0x1d0dc7df,0x1159bf6f,0x1dbf66a3,0x1ef8ec2f,0x1b6d71f9,0x3d39dfd,0x1493af7f,0x1fae3acd,0x114df3bf,0x17aef7a1,0x1b275bdd,0x4fbe53f,0x16fdbd7,0x1a9d53df,0x3dc9bdf,0xd5d9e5f]),
(31,#[0x7fffffff,0x3678306e,0xf283ed4,0x2645a37a,0x5fe5990,0x622394ee,0x4c2d3566,0x68f34e90,0x1163eba8,0xb87f318,0x69185c5e,0x2bc84b9c,0x25b11cb6,0x5681f1aa,0x38d4eb0a,0x5236e26a,0x56476c4a,0x50d72b1c,0x558f816a,0x6d388da4,0x39d213d4,0x7a3a1896,0x18cfe1d0,0x15d7c688,0x972cf16,0x66acb432,0x7729c446,0x99a7fa0,0x5ec5a264,0x2b7c14f0,0x760c1e6c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13297 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13297 basis (-173) (-110)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13297 basis (-109) (-46)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13297 basis (-45) 18=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13297 basis 19 82=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13297 basis 83 146=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13297 basis 147 210=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13297 basis 211 274=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13297 basis 275 338=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13297 basis 339 402=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13297 basis 403 466=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13297 basis 467 530=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13297 basis 531 555=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13297x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13297 1533311 1816363910197=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-173)) (u:=555) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-110)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-46)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤18
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤82
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤146
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤210
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤274
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤338
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤402
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤466
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤530
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
