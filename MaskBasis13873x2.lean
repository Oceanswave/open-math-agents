import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1697517,248369,1409398,1117379,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x13,0xd,0xd,0x13]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0xfc,0x55a,0x6d2,0x366,0x71c,0x38e,0x66c,0x4b6,0x5aa,0x3f0]),
(13,#[0x1,0x95,0x113,0x1141,0x10d,0x681,0x1809,0x407,0x59,0xc21,0xa3,0x1221,0xa41]),
(17,#[0x1ffff,0x1536c,0x19cd2,0xc7c6,0xf1ac,0xbf44,0x1781e,0x17532,0x16ed0,0x2dda,0x132ba,0x1e07a,0x8bf4,0xd63c,0x18f8c,0x12ce6,0xdb2a]),
(19,#[0x1,0x6a19e,0x3c9d4,0x132ee,0x1fb18,0x5c726,0x474f4,0x4dea4,0x52be8,0x6874e,0x72e16,0x17d4a,0x257b2,0x2f2e2,0x64e3a,0x18df8,0x774c8,0x2b93c,0x79856]),
(23,#[0x1,0x116b5d,0x471379,0xd5657,0x253f43,0x5a8f83,0x14b337,0x7a4565,0x5d320f,0xc39dd,0x77c885,0x79a4e1,0x7259f,0x2113ef,0x3b9c31,0x704cbb,0x26a25f,0x6ccd29,0x41f15b,0x42fca5,0x6a6ab1,0x1ec8e3,0x3ad689]),
(29,#[0x1fffffff,0x1bfae3ac,0x1e2fee72,0x1de3ef64,0x1ef437ae,0x1b8fbfd0,0x1edfb43a,0x9f7ca7e,0xfb7ecd4,0xddded72,0xf7f53aa,0x1c7e76da,0xfb28fee,0x176797da,0x124ebdfe,0x1fef5c92,0x16fa79ba,0x1dfc537c,0x16db9f8e,0x1572bfbc,0x13adeeec,0xacdfb7c,0x1f94fbe4,0x170b7ede,0x2ff7c76,0x1d7b0bde,0x9bdf1ee,0x139dfd1e,0xd71d7f6]),
(31,#[0x1,0x4af9ce14,0x70dcab92,0x7c0a78d6,0x6e45e3a4,0x55e7d86,0x3fe0519c,0x5199d36a,0x7cad6432,0x167d196c,0x157362bc,0x5af66468,0x1babe950,0x4f7c96c0,0x730796c6,0x65b10d7c,0x3eb08da6,0x6369e0ce,0x3693ef2,0xa97d5d8,0x16266f5a,0x3d46cea8,0x3698be68,0x4c26b53e,0x56cb998a,0x398a07fc,0x61be7aa0,0x25c7a276,0x6b1e503e,0x49d53b0e,0x28739f52])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13873 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13873 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13873 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13873 basis 5 68=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13873 basis 69 132=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13873 basis 133 196=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13873 basis 197 260=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13873 basis 261 324=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13873 basis 325 388=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13873 basis 389 452=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13873 basis 453 516=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13873 basis 517 580=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13873 basis 581 644=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13873 basis 645 699=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13873x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13873 1634013 224567081317=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-123)) (u:=699) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-60)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤4
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤68
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤132
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤196
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤260
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤324
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤388
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤452
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤516
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤580
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤644
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
