import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5592057,1006445,340397,138652,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x1,0x33,0xf,0x2b,0x55,0x71,0x4d]),
(11,#[0x1,0x66c,0x6d2,0x3f0,0x38e,0x55a,0x5aa,0x71c,0xfc,0x4b6,0x366]),
(13,#[0x1fff,0x37f,0x157d,0x1a6f,0x1dd9,0x14f7,0x1e75,0xb9f,0x1bcb,0x6ef,0x1d97,0xfab,0x1fb1]),
(17,#[0x1,0x1fada,0xfbe6,0x15f3e,0x17eb6,0xfabe,0x18dfe,0x1bfd8,0xcfbe,0x1f7cc,0x6ff6,0x1fec6,0x1f57c,0x1b5fa,0x1f3ea,0x19f7c,0x16d7e]),
(19,#[0x7ffff,0x6868e,0x6c856,0x12bcc,0x29b1c,0x5d6a0,0x570d8,0x7ce4,0x58978,0x44766,0x66e22,0x1e91a,0x273e0,0x1b0ea,0x56ba,0x38d94,0x33d48,0x6a136,0x71616]),
(23,#[0x7fffff,0x9f0e5,0xd6bb,0x6da845,0x1445e7,0x85ccf,0x68b299,0x5cf049,0x137435,0x570d45,0x50d077,0x538335,0x2cc1cb,0x6e0b0b,0x22b0eb,0x2c2ec9,0x120f3b,0x194d17,0x733a11,0x67a229,0x2215b7,0x5d6b01,0x270f91]),
(29,#[0x1fffffff,0x56b50,0x14451188,0xb0c3410,0x981c0c8,0x451188a,0x7380380,0x1a082c30,0x120a504a,0x12825482,0x1c0c84c,0x9009326,0xad6a00,0x9920126,0xe700700,0x38039c,0x19201264,0x15ad40,0x19324024,0xc84c0e0,0x104a9052,0x14829412,0x30d0416,0x700738,0x14462288,0x4c0e064,0x20b0c34,0x462288a,0x2b5a800]),
(31,#[0x7fffffff,0x25192cbb,0xc7247c7,0x6623970d,0x10b57a1d,0xb3c80fd,0x693d085b,0x382fa391,0x17448b73,0x5b136263,0x408a5ff1,0x11abaa8d,0x28c21be7,0x7068716d,0x4e8549ab,0x24acf643,0x426f3525,0x5592a173,0x368e160f,0x67d84315,0x3155d589,0xffa5103,0x4646c8db,0x4ed122e9,0x9c5f41d,0x5a10bc97,0x3f013cd1,0x385ead09,0x30e9c467,0x63e24e31,0x5d3498a5])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12689 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12689 basis (-653) (-590)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12689 basis (-589) (-526)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12689 basis (-525) (-462)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12689 basis (-461) (-398)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12689 basis (-397) (-334)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12689 basis (-333) (-270)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12689 basis (-269) (-206)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12689 basis (-205) (-142)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12689 basis (-141) (-78)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12689 basis (-77) (-14)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12689 basis (-13) 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12689 basis 51 114=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12689 basis 115 178=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12689 basis 179 220=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12689x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 12689 1429358 1670868605830=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-653)) (u:=220) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-590)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-526)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-462)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-398)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-334)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-270)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-206)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-142)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-78)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-14)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤50
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤114
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤178
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
