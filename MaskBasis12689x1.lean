import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1840637,340397,1006445,559832,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x1,0x36,0x1e,0x6a,0x56,0x78,0x6c]),
(11,#[0x1,0x19b,0x16d,0x60f,0x473,0x2b5,0x2d5,0x4e3,0x707,0x369,0x599]),
(13,#[0x1fff,0x11fd,0x1d5b,0x1f65,0x1bcd,0x1797,0x1eb9,0x75f,0x1a7b,0xcf7,0x9bf,0x16af,0xfe3]),
(17,#[0x1,0x1eb6b,0x1be67,0x1cfab,0xb6bf,0xf9f5,0x1ec6f,0x37fb,0x67df,0x1ef99,0x17fb1,0x1d8df,0xbe7d,0x1f5b5,0x157cf,0x199f7,0x15b5f]),
(19,#[0x7ffff,0x5b8b0,0x26da8,0x3d486,0x1c6ca,0x7415a,0xea36,0x39f02,0x47a46,0x22cdc,0x3b344,0x625e2,0x40f9c,0x6c570,0x5a82e,0x53638,0x612bc,0x15b64,0xd1da]),
(23,#[0x7fffff,0x45387c,0x60375a,0x15b744,0x3d114e,0x3cce84,0x17329a,0x79d920,0xbb256,0x4561d6,0x5ee0b0,0x72d660,0x66b4e,0xd077a,0x6b86a2,0x6a4dd0,0x49b9e,0x594ce8,0x21733c,0x7288bc,0x22eda8,0x5aec06,0x3e1ca2]),
(29,#[0x1fffffff,0x15ad40,0x451188a,0x30d0416,0x1c0c84c,0x462288a,0x38039c,0xb0c3410,0x104a9052,0x120a504a,0x4c0e064,0x9920126,0x56b50,0x19324024,0x7380380,0x700738,0x9009326,0x2b5a800,0x19201264,0x981c0c8,0x14829412,0x12825482,0x20b0c34,0xe700700,0x14451188,0xc84c0e0,0x1a082c30,0x14462288,0xad6a00]),
(31,#[0x7fffffff,0x16e9a4c5,0x4638f893,0x446761d3,0x75684b85,0x404f345f,0x3421792f,0x689c5f41,0x3a676891,0x11b7191b,0x251031ff,0x2aeac4b1,0x1f610c57,0x76d1c2c1,0x39d592a1,0x54961379,0x1ec8692b,0x549ab9d,0x3438b6f,0x6a3086f9,0xd235755,0x7f8c08a5,0x5898ed89,0x916e65d,0x2fa3917,0x749e842d,0x7a2cf203,0x21d216af,0x4b86e623,0x491f1c63,0x23259769])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12689 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12689 basis (-220) (-157)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12689 basis (-156) (-93)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12689 basis (-92) (-29)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12689 basis (-28) 35=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12689 basis 36 99=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12689 basis 100 163=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12689 basis 164 227=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12689 basis 228 291=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12689 basis 292 355=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12689 basis 356 419=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12689 basis 420 483=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12689 basis 484 547=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12689 basis 548 611=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12689 basis 612 653=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12689x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 12689 1429358 1508077543663=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-220)) (u:=653) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-157)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-93)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-29)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤35
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤99
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤163
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤227
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤291
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤355
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤419
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤483
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤547
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤611
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
