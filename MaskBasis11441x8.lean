import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5912237,585569,249966,33691,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x6,0x14,0xa,0x18]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x7ff,0x714,0x3b0,0x166,0x5a8,0x6c2,0x436,0x15a,0x668,0xdc,0x28e]),
(13,#[0x1,0x16f7,0x1db7,0x157f,0xf9f,0x1ff1,0x1ddd,0xeef,0x3ff,0x1e7d,0x1fab,0x1b6f,0x1bdb]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x172f0,0x477a0,0x69516,0x746a2,0x129da,0x38936,0x38b58,0x6e606,0x338e8,0x171cc,0x60676,0x1ad1c,0x6c91c,0x5b948,0x4562e,0x68a96,0x5ee2,0xf4e8]),
(23,#[0x1,0x15d28f,0x662f7,0x68635d,0x47d3d,0x60dd63,0x2d9179,0x32e8cd,0x51257b,0x1f1a53,0x7914a7,0x43ed91,0x9b7c3,0x65289f,0x4a58f9,0x5ea48b,0x33174d,0x1e89b5,0x46bb07,0x3cbe21,0x3ac617,0x6f4661,0x714ba9]),
(29,#[0x1fffffff,0x171b6ebd,0x1cfc4f79,0x1c7af657,0x1ad7bfc1,0xf71f7d1,0x1f94bb37,0x13fa597b,0xf77d8ab,0x1cd535ef,0x17bdf90b,0xecef27d,0xfef0d97,0x1dcdc5f3,0x196bbf65,0x9bf75a7,0x13e8ecef,0x1a6c3dfd,0xf93dcdd,0x1427ef7b,0x1deb2acf,0x1546fbbd,0x17a697f3,0x1b374a7f,0x2fbe3bd,0xff7ad7,0x1a9bd78f,0x7bc8fcf,0xf5db63b]),
(31,#[0x7fffffff,0x55e09cb4,0x6372ed10,0x5061d4f6,0x7c5b2b08,0x2f5b3450,0x73107d16,0x59c4f550,0x2ee522ca,0x5066d87a,0xdba338a,0x3353e5a0,0x3f5b0314,0x36bc02ce,0x7793b120,0x661f3530,0xcacf866,0x48dc9ee,0x73403d6c,0x28c0dafc,0x5a7cacc,0x51cc5db0,0x5e1b660a,0x5344a774,0xaaf239a,0x68be08ce,0xa2cdaf4,0x10d4da3e,0x6f2b860a,0x8b74ec6,0x2d3907aa])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis (-518) (-455)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis (-454) (-391)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis (-390) (-327)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis (-326) (-263)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis (-262) (-199)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis (-198) (-135)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis (-134) (-71)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis (-70) (-7)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis (-6) 57=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis 58 121=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11441 basis 122 185=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11441 basis 186 221=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x8 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 280883617782=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-518)) (u:=221) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-455)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-391)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-327)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-263)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-199)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-135)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-71)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-7)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤57
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤121
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤185
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
