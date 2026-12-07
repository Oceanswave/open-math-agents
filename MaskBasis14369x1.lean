import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2770067,1122898,802075,663408,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x7ff,0x345,0xb3,0xe5,0x50d,0x583,0x41b,0x30b,0x271,0x4d1,0x22d]),
(13,#[0x1fff,0x6fe,0x15f6,0x137e,0x1d9e,0x1ef4,0x1d7c,0xfae,0xbde,0x1e6e,0x1fb2,0x1bea,0x1fd8]),
(17,#[0x1,0xde0f,0x28ff,0x12f4d,0x5775,0x18eb5,0x1927b,0x1729d,0x11d9b,0x166e3,0xe53b,0x17927,0xb5c7,0xbba9,0xcbd3,0x1fc51,0x1c1ed]),
(19,#[0x1,0x55d25,0x3263b,0x3cc71,0x4a5c7,0x2745d,0xbf0b,0x7710b,0x35897,0x4fc91,0x93f3,0x691ad,0x508ef,0x50fd1,0x3a2e5,0x63a53,0xe33d,0x5c64d,0x24bab]),
(23,#[0x7fffff,0x3c6d30,0x5ba528,0xbdd82,0x338ec8,0x3a231e,0x51caa6,0x441f66,0x5e5ac0,0x682cae,0xf895c,0x2d6266,0x6646b4,0x3a91f0,0x753416,0x35a7a,0x66f822,0x65538a,0x78c45c,0x1371cc,0x41bbd0,0x14a5da,0xcb63c]),
(29,#[0x1fffffff,0x1f3ee6e2,0x1ebc7ea6,0x1ef7e42e,0x1ff66e94,0xb2f73fa,0x1eb2acfe,0x1d6bdfe,0x1efee9b0,0x6dbaf6e,0x172d77ec,0x1f9e7bc8,0xef27d76,0x117df1de,0x55bddf6,0x1beef6a8,0x1ee3efa2,0x1baf93dc,0x4f79e7e,0xdfbad3a,0x1dbd76d8,0x365dfde,0x1fef5ae0,0x1fcd535e,0x17f3bd34,0xa5d9bfe,0x1d09fbde,0x195f8f5e,0x11d9df3e]),
(31,#[0x1,0x2c174cf3,0x18f0572f,0x62bf980d,0x1395ae55,0x53bc09f1,0x69488afb,0x1c0f89bd,0x465e9333,0x369262e7,0x224bdfa1,0x5126ba9b,0x68c675c5,0x386b3479,0x42e145fb,0x35e4b487,0x612d27ad,0x5fa28743,0x1e2cd61d,0x23ae6317,0x595d648b,0x5fbd245,0x6746496d,0x4cc97a63,0x3d91f039,0x5f511297,0xf903dcb,0x2a75a9c9,0x3019fd47,0x74ea0f19,0x4f32e835])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14369 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14369 basis (-501) (-438)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14369 basis (-437) (-374)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14369 basis (-373) (-310)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14369 basis (-309) (-246)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14369 basis (-245) (-182)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14369 basis (-181) (-118)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14369 basis (-117) (-54)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14369 basis (-53) 10=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14369 basis 11 74=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14369 basis 75 138=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14369 basis 139 202=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 14369 basis 203 266=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 14369 basis 267 330=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 14369 basis 331 358=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14369x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 14369 1722423 1473903341152=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-501)) (u:=358) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-438)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-374)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-310)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-246)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-182)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-118)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-54)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤10
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤74
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤138
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤202
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤266
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤330
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
