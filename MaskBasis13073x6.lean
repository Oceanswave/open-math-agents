import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2651199,679726,789569,207311,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0xd,0x13,0x13,0xd]),
(7,#[0x1,0x78,0x6a,0x36,0x6c,0x56,0x1e]),
(11,#[0x7ff,0x496,0x31c,0x54a,0x1f0,0x664,0x266,0xf8,0x52a,0x38c,0x692]),
(13,#[0x1fff,0x888,0x242,0x380,0x1024,0x20c,0x2a,0x1500,0xc10,0x902,0x70,0x1090,0x444]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x7c919,0x3ab49,0x176b1,0x5b8c9,0x6e217,0x467a3,0x6162f,0x278e9,0x29d17,0x68b95,0x171e5,0x74687,0x45e63,0x68477,0x131db,0xd6e9,0x12d5d,0x1893f]),
(23,#[0x7fffff,0x2553c9,0xd7263,0x2e2317,0x4b62f,0x62f883,0xda91d,0x3a8e49,0x1424df,0x3197b,0x6848af,0x1bc583,0x41a3d9,0x751217,0x5e98c1,0x7b2429,0x12715d,0x3895b1,0x411f47,0x746d21,0x68c475,0x464eb1,0x13caa5]),
(29,#[0x1fffffff,0xc844e20,0x12d60480,0xa90a812,0x832c8a0,0x16295008,0x6620906,0x99d60,0x12406c22,0x831c1c,0x19a02248,0x7a012a0,0xe1a034,0x808438e,0x151160a,0x141a22a0,0x1c708404,0xb0161c0,0x1520178,0x4910166,0xe0e3040,0x110d8092,0x1ae6400,0x18241198,0x402a51a,0x144d304,0x12054254,0x481ad2,0x11c884c]),
(31,#[0x1,0x53b4eaa2,0x764ece24,0x38e0ed8e,0x7a7c24b8,0x1f4171ba,0x5ed1e854,0x2195b4f6,0x2e986fe0,0x43684bde,0x17ab6546,0x7919dc68,0x76e8b312,0x2b9ef20c,0x4d12d736,0x16bbf38,0x1cfdd680,0x6ceb48b2,0x304f79d4,0x48cd176e,0x163b989e,0x62a6d5e8,0x7bd216c2,0x7f61974,0x6f2da984,0x2a178b7a,0x5d8e82f8,0x1d243e5e,0x71b7071c,0x2473726e,0x45572dca])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-403) (-340)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-339) (-276)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-275) (-212)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-211) (-148)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-147) (-84)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis 45 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis 109 172=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis 173 236=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 237 300=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 301 364=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 365 428=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 429 468=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x6 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 1383385742852=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-403)) (u:=468) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-340)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-276)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-212)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-148)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-84)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-20)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤44
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤108
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤172
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤236
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤300
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤364
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤428
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
