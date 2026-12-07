import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1561675,1189698,745415,719402,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x1,0x33,0xf,0x2b,0x55,0x71,0x4d]),
(11,#[0x1,0x556,0x336,0x1ce,0x5b4,0x7e0,0x7e,0x2da,0x738,0x6cc,0x6aa]),
(13,#[0x1,0x390,0x12a,0x1902,0x44c,0x2c2,0xa0c,0xc14,0x10d0,0xc88,0x1026,0x1520,0x270]),
(17,#[0x1,0xfbe6,0x17eb6,0x18dfe,0xcfbe,0x6ff6,0x1f57c,0x1f3ea,0x16d7e,0x1fada,0x15f3e,0xfabe,0x1bfd8,0x1f7cc,0x1fec6,0x1b5fa,0x19f7c]),
(19,#[0x7ffff,0x64569,0x39643,0x5aa31,0x4b827,0xfa45,0x62d89,0x5303d,0x20cbd,0x1d583,0x41ab9,0x3d305,0x3c0cb,0x11b47,0x225f1,0x641d3,0xc55b,0x4269d,0x16a27]),
(23,#[0x1,0x33b730,0x1f0f8a,0x43f0b6,0x57ea44,0x5b6954,0x204fbe,0x52b636,0x663ab8,0x79b06c,0x639b38,0x2ea2ba,0x5d4574,0x1cd9c6,0x360d9e,0x1d5c66,0x6c6d4a,0x7df204,0x2a96da,0x2257ea,0x6d0fc2,0x51f0f8,0xcedcc]),
(29,#[0x1fffffff,0x7fbd6b8,0x11beef6a,0x187bfba6,0x1c5f3ee6,0x1af7f354,0x1f45ee3e,0x17b71b6e,0xfd4debc,0x1de9a5fc,0x1f27b9ba,0x16bbf65c,0x1efc85de,0x12ecdff2,0x9ef3cfc,0xfcf3de4,0x13fecdd2,0x1ee84fde,0xe9bf75a,0x1767793e,0xfe965ee,0xf5ecafc,0x1db63b7a,0x1f1de8be,0xab3fbd6,0x19df3e8e,0x1977f786,0x15bddf62,0x75af7f8]),
(31,#[0x1,0x2a38fc71,0x5dd81f81,0x660cf927,0x23f7e281,0x6338398f,0x7d6904b5,0x30d39b39,0x5c0eea2b,0x1781e96d,0x2d4b4ad5,0x598e6719,0x2ab26d93,0x4a29d66b,0x4b45a74b,0x3720276f,0x76e404ed,0x52e5a2d3,0x566b9453,0x49b64d55,0x18e6719b,0x2b52d2b5,0x369781e9,0x5457703b,0x1cd9cb0d,0x2d2096bf,0x719c1cc7,0x147efc5,0x649f3067,0x1f81bbb,0xe3f1c55])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12641 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12641 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12641 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12641 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12641 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12641 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12641 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12641 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12641 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12641 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12641 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12641 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12641 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12641 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12641 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12641 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12641 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12641 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12641 basis 1089 1152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 12641 basis 1153 1216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 12641 basis 1217 1269=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12641x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 12641 1421255 1175421591108=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1269) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤64
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤128
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤192
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤256
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤320
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤384
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤448
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤512
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤576
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤640
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤704
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤768
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤832
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤896
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤960
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤1024
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤1088
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤1152
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤1216
  · exact zone_clear z18 (by omega) h18
  exact zone_clear z19 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
