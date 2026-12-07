import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2474805,478556,902725,156298,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x7ff,0x4b4,0x718,0x552,0x3e0,0x64c,0x326,0x7c,0x4aa,0x18e,0x2d2]),
(13,#[0x1fff,0x1bae,0xe7e,0xfce,0x17f4,0x176e,0x12fe,0x1fd2,0x1dba,0xbfa,0x1cfc,0x1f9c,0x1d76]),
(17,#[0x1,0xde0f,0x28ff,0x12f4d,0x5775,0x18eb5,0x1927b,0x1729d,0x11d9b,0x166e3,0xe53b,0x17927,0xb5c7,0xbba9,0xcbd3,0x1fc51,0x1c1ed]),
(19,#[0x7ffff,0x66c46,0x2929e,0x5685a,0x4c974,0x27f20,0x233cc,0xf0ba,0x31f18,0x5561a,0x586aa,0x18f8c,0x5d0f0,0x33cc4,0x4fe4,0x2e932,0x5a16a,0x79494,0x62366]),
(23,#[0x7fffff,0x1e6709,0x17a869,0x94bb3,0x423ec9,0x6b811b,0x45c725,0x660c57,0x74584b,0x289c1f,0x298bc5,0xd64ad,0x3526b1,0x23d195,0x783915,0x521a2f,0x6a3067,0x24e3a3,0x5881d7,0x137c43,0x4dd291,0x1615e9,0x10e679]),
(29,#[0x1,0x4090753,0x95130d,0x191c100b,0x10708d9,0x714923,0xb080ac5,0x1a0231a1,0x4851e9,0x1680428d,0x1041ac0d,0x2809947,0x26c5211,0x9ae023,0xf214421,0x108a13d,0x1101d641,0x2128d91,0x18a64051,0xc0d6083,0xc50805b,0x5e28481,0x1631017,0x8d40435,0x1124a381,0x6c43821,0x14020e27,0xc322a41,0x12b82409]),
(31,#[0x1,0x2ad2c6f8,0x589cf748,0x6a3cfa90,0x779592e0,0x42fae992,0x7dcc4ba0,0x5437197a,0x6b2ed622,0x3ea87926,0x7449eb8c,0x4b06a67e,0x3ae7e4a0,0x293197f8,0x23611f6e,0x3530799e,0x799e0cac,0x76f886c4,0x1fe98c94,0x527e75c,0x7e6560d2,0x31d7922e,0x649e157c,0x446b74d6,0x5e98ec2a,0x5d233be,0x49975f42,0x749a9ee,0x95f3c56,0x12ef391a,0x1f634b54])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13217 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13217 basis (-274) (-211)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13217 basis (-210) (-147)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13217 basis (-146) (-83)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13217 basis (-82) (-19)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13217 basis (-18) 45=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13217 basis 46 109=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13217 basis 110 173=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13217 basis 174 237=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13217 basis 238 301=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13217 basis 302 365=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13217 basis 366 429=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13217 basis 430 493=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13217 basis 494 518=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13217x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 13217 1519495 533114012074=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-274)) (u:=518) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-211)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-147)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-83)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-19)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤45
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤109
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤173
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤237
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤301
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤365
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤429
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤493
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
