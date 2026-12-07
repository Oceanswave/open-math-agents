import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3785479,662249,407116,251637,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x7f,0x26,0x1c,0x4a,0x52,0x38,0x64]),
(11,#[0x7ff,0xe3,0x40f,0x499,0x255,0x12d,0x349,0x2a5,0x193,0x703,0x471]),
(13,#[0x1,0x1203,0x825,0x40b,0x611,0x161,0xc5,0x8c1,0x1a1,0x219,0x1409,0x905,0x1013]),
(17,#[0x1ffff,0x18be8,0x1f462,0x1ce92,0xbe8c,0xb9d2,0xe92e,0x973a,0x62fa,0x17d18,0x173a4,0x1d25c,0x12e74,0xc5f4,0x125ce,0x118be,0x5f46]),
(19,#[0x7ffff,0x5129d,0x66171,0x31745,0x39781,0x1c49b,0x5b033,0x25b45,0x5e823,0x62d61,0x6b47,0x4417b,0x22da5,0x4c0db,0x59239,0x1e9d,0x22e8d,0xe867,0x3948b]),
(23,#[0x7fffff,0x45e12d,0x2126f9,0x598347,0x1c5749,0x2e8c47,0x279295,0x717c41,0x17b063,0x54485f,0x58b895,0x49d631,0xc6b93,0x291d1b,0x7a122b,0x460de9,0x23e8f,0x2949e5,0x623175,0x12ea39,0x62c19b,0x1f6485,0x3487a3]),
(29,#[0x1fffffff,0xc662090,0x680e1a0,0x2f01520,0x14a34402,0x89c40c8,0x133ac00,0x1010871c,0x1892202c,0x10289a6,0x12025ac0,0x1b08a480,0x458282a,0x38c101c,0x8150952,0x12a42a04,0xe020c70,0x15050688,0x494436,0xd69012,0x19645020,0xd011246,0xe384202,0xd7320,0x4c08e44,0x1008b14a,0x12a03d0,0x161c058,0x241198c]),
(31,#[0x1,0x6e349b49,0x69ed1a61,0x3b8d6227,0x29c6bca3,0x7520fac3,0x1e8e84b7,0xbf3980f,0x4dd2e42d,0xecaadc9,0x7f665805,0x1c1457dd,0x42b8c5bd,0x130f9f23,0x41caaa5f,0x1a654d2f,0x74b2a659,0x7a555383,0x44f9f0c9,0x3da31d43,0x3bea2839,0x201a66ff,0x13b55371,0x34274bb3,0x7019cfd1,0x6d217179,0x435f04af,0x453d6395,0x6446b1dd,0x658b797,0x12d92c77])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11953 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11953 basis (-514) (-451)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11953 basis (-450) (-387)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11953 basis (-386) (-323)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11953 basis (-322) (-259)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11953 basis (-258) (-195)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11953 basis (-194) (-131)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11953 basis (-130) (-67)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11953 basis (-66) (-3)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11953 basis (-2) 61=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11953 basis 62 125=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11953 basis 126 189=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11953 basis 190 253=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11953 basis 254 316=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11953x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11953 1306818 841810843952=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-514)) (u:=316) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-451)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-387)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-323)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-259)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-195)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-131)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-67)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-3)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤61
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤125
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤189
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤253
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
