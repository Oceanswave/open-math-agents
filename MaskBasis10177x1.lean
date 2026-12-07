import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3273490,793547,267994,222759,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x1,0x33,0xf,0x2b,0x55,0x71,0x4d]),
(11,#[0x1,0x13e,0x574,0x25e,0x732,0x6b8,0x1d6,0x4ce,0x7a4,0x2ea,0x7c8]),
(13,#[0x1fff,0x1820,0xe00,0x484,0x2a0,0x1108,0x92,0x1240,0x422,0x150,0x848,0x1c,0x106]),
(17,#[0x1ffff,0xaf3d,0x1277b,0x1bee1,0x1974f,0x1cdd9,0xf6ab,0x5a7f,0x1b0df,0x1ec37,0x1f969,0x155bd,0x6ecf,0x1cba7,0x1df7,0x17b93,0xf3d5]),
(19,#[0x7ffff,0xbeb0,0x44daa,0x2d986,0x3464e,0x711ca,0x1ca3c,0x1af42,0x4b256,0x260fc,0x3f064,0x6a4d2,0x42f58,0x3c538,0x5388e,0x7262c,0x619b4,0x55b22,0xd7d0]),
(23,#[0x7fffff,0x41d48f,0x3042f7,0x7822cd,0xe5535,0x4dc73,0x2ed059,0x31e0cb,0x11ad33,0x374a51,0x5035a7,0x479d11,0x8b9e3,0x65ac0b,0xa52ed,0x4cb589,0x53078d,0x1a0b75,0x4e3b21,0x2caa71,0x33441f,0x6f420d,0x712b83]),
(29,#[0x1,0x1fbe69ba,0x1eeb6fe4,0x17f2fe3c,0x1ef7f638,0x1f1cfbf8,0x1dfead72,0x19fb8dde,0x1fb6adea,0xc53fff6,0x1fed5fc2,0x1f2eeafa,0xedbbfa6,0x19cfb7dc,0xa5bfb7e,0x1fb7f694,0xefb7ce6,0x197f76dc,0x17d5dd3e,0x10feadfe,0x1bfff28c,0x15ed5b7e,0x1eec77e6,0x13ad5fee,0x7f7ce3e,0x71bfbde,0xf1fd3fa,0x9fdb5de,0x17659f7e]),
(31,#[0x1,0x74f166b0,0x3e34ef02,0x7a639992,0x5efd0a24,0x67f51d8,0x6bc9690e,0x798f0572,0x22ecaeb2,0x137a703e,0x11297bea,0x633ae2e8,0x3ccba0d6,0x3bf450e8,0x2a9395ae,0x25b73a32,0x4c5ceda4,0x75a9c954,0x170a2fdc,0x6b05d33c,0x17475cc6,0x57de9488,0x7c0e5ec8,0x4d753744,0x4ea0f19e,0x709693d6,0x1b8afe60,0x2450bf7a,0x4999c65e,0x40f72c7c,0xd668f2e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10177 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10177 basis (-998) (-935)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10177 basis (-934) (-871)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10177 basis (-870) (-807)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10177 basis (-806) (-743)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10177 basis (-742) (-679)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10177 basis (-678) (-615)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10177 basis (-614) (-551)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10177 basis (-550) (-487)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10177 basis (-486) (-423)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10177 basis (-422) (-359)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10177 basis (-358) (-295)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10177 basis (-294) (-231)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10177 basis (-230) (-167)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10177 basis (-166) (-103)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10177 basis (-102) (-39)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10177 basis (-38) 25=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10177 basis 26 89=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10177 basis 90 153=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10177 basis 154 217=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10177 basis 218 281=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10177 basis 282 337=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10177x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10177 1026667 712468058367=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-998)) (u:=337) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-935)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-871)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-807)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-743)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-679)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-615)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-551)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-487)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-423)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-359)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-295)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-231)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-167)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-103)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-39)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤25
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤89
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤153
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤217
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤281
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
