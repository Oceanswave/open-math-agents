import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4669923,902725,478556,82025,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x1,0x59,0x63,0x35,0x2d,0x47,0x1b]),
(11,#[0x7ff,0x496,0x31c,0x54a,0x1f0,0x664,0x266,0xf8,0x52a,0x38c,0x692]),
(13,#[0x1fff,0x16eb,0x1ce7,0x73f,0x1e97,0x1b75,0x5fd,0xfe9,0xbb7,0x1a5f,0x1f39,0x19cf,0x15db]),
(17,#[0x1,0xde0f,0x28ff,0x12f4d,0x5775,0x18eb5,0x1927b,0x1729d,0x11d9b,0x166e3,0xe53b,0x17927,0xb5c7,0xbba9,0xcbd3,0x1fc51,0x1c1ed]),
(19,#[0x7ffff,0x1b11b,0x129e5,0x216ab,0x17499,0x4813f,0x4c467,0x68785,0x63e3,0x2ab0d,0x30d55,0x47c61,0x21e17,0x66233,0x7c813,0x192e9,0x55685,0x27949,0x588d9]),
(23,#[0x7fffff,0x648733,0x3d2585,0x52919b,0x1be219,0x762075,0x2349c7,0x33ea3,0x68be9,0x70722b,0x2a3d19,0x2c5a93,0x495a35,0x18bc55,0x544e0f,0x17d161,0x457cc1,0x6392c5,0x2e046f,0x1847d9,0x59894b,0x21a4bd,0x4ce127]),
(29,#[0x1,0x995c120,0x120b0c8a,0x389e804,0x870426c,0x124a3818,0x146a021a,0xb858c40,0x1204bc50,0x100b6c50,0xd608360,0x532028e,0x884a364,0x106203ac,0x27a108a,0x14421790,0xd701182,0x9b14844,0x1c501328,0x1b041ac,0x28db402,0x28f4812,0x8c6874,0x1610158a,0x6071492,0xd908384,0x805e470,0x144c3412,0x120ea64]),
(31,#[0x1,0x50fb1a5a,0x2344bbce,0x3c5612be,0x4d4f7074,0x65d7d0a4,0xba4677c,0x55e98ec2,0x35a235ba,0x2af99278,0x7922e63a,0x32b0697e,0x149f9d70,0x43fd3192,0x6276f886,0x32b3ccf0,0xf33cd4c,0x611f6e46,0x498cbfc2,0xeb9f928,0x7e960d4c,0x5c67449e,0x1e499f54,0x5dac45ac,0x437197aa,0x3ee625d0,0x250beba6,0x2e0ef2b2,0x7d486a3c,0x73dd22c4,0x5a58df0a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13217 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13217 basis (-518) (-455)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13217 basis (-454) (-391)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13217 basis (-390) (-327)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13217 basis (-326) (-263)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13217 basis (-262) (-199)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13217 basis (-198) (-135)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13217 basis (-134) (-71)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13217 basis (-70) (-7)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13217 basis (-6) 57=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13217 basis 58 121=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13217 basis 122 185=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13217 basis 186 249=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13217 basis 250 274=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13217x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 13217 1519495 420704743527=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-518)) (u:=274) (by decide) (by decide)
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
  by_cases h11 : n≤249
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
