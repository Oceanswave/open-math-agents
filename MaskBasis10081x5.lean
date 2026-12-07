import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1449232,695899,670183,76515,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x1,0x5a,0x66,0x3c,0x3c,0x66,0x5a]),
(11,#[0x1,0x179,0x563,0x297,0x627,0x399,0x19d,0x647,0x695,0x46b,0x1e9]),
(13,#[0x1fff,0x1240,0x1820,0x422,0xe00,0x150,0x484,0x848,0x2a0,0x1c,0x1108,0x106,0x92]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x30ea3,0x4e40f,0xed0d,0x20ad7,0x312f1,0x10adb,0x328e3,0x4d11d,0x4af3,0x4f521,0x388b3,0x4714d,0x5b509,0xf48d,0x6b505,0x30b71,0x70273,0x4570d]),
(23,#[0x7fffff,0x3af62,0x551e8c,0x4584be,0x766252,0x4b0af4,0x3067d4,0x5a3592,0x2e392c,0x7093cc,0x64df10,0x1c8af8,0x1f5138,0x8fb26,0x33c90e,0x349c74,0x49ac5a,0x2be60c,0x2f50d2,0x4a466e,0x7d21a2,0x3178aa,0x46f5c0]),
(29,#[0x1fffffff,0xd535efe,0x13dcdd7c,0x8fcf3de,0x197b9fd2,0xef9f476,0x1707fbd6,0x17b8fbe8,0xb5dfb2e,0x1ba53fec,0x17b2bf1e,0x6cbbfbc,0x1ded51be,0x1edc6dba,0x1def7e42,0x109fbdee,0x176d8ede,0x1f62adee,0xf7f74d8,0x1e3f537a,0xdff2976,0x1d37eeb4,0x5f7c77a,0x1af7f83a,0x1b8be7dc,0x12fe77a6,0x1ef3cfc4,0xfaecef2,0x1fdeb2ac]),
(31,#[0x7fffffff,0x4519ce8b,0x707642c7,0x7c234e0d,0x3a047a3d,0xd0ce1f5,0x3af4085b,0x92db3a3,0x1fcc0571,0x5a5b0a47,0x54a355b1,0x50b38ccd,0xac8bb65,0x794c3345,0x45874ca7,0x5addd41,0x2bbb5a1,0x6532e1a3,0x22cc329f,0x26dd1351,0x3331cd0b,0xdaac52b,0x6250da5b,0xea033f9,0x45cdb491,0x5a102f5d,0x2f8730b1,0x3c5e205d,0x3072c43f,0x63426e0f,0x517398a3])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10081 basis (-900) (-837)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10081 basis (-836) (-773)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10081 basis (-772) (-709)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10081 basis (-708) (-645)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10081 basis (-644) (-581)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10081 basis (-580) (-517)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10081 basis (-516) (-453)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10081 basis (-452) (-389)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10081 basis (-388) (-325)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10081 basis (-324) (-261)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10081 basis (-260) (-197)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10081 basis (-196) (-133)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10081 basis (-132) (-69)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10081 basis (-68) (-5)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10081 basis (-4) 59=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10081 basis 60 123=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10081 basis 124 187=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10081 basis 188 251=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10081 basis 252 315=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10081 basis 316 379=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10081 basis 380 443=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10081 basis 444 507=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10081 basis 508 571=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10081 basis 572 635=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10081 basis 636 699=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10081 basis 700 763=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10081 basis 764 827=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10081 basis 828 867=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10081x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 10081 1012174 715293707658=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-900)) (u:=867) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-837)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-773)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-709)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-645)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-581)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-517)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-453)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-389)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-325)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-261)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-197)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-133)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-69)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-5)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤59
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤123
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤187
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤251
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤315
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤379
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤443
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤507
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤571
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤635
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤699
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤763
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤827
  · exact zone_clear z26 (by omega) h26
  exact zone_clear z27 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
