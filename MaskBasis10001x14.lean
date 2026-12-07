import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3331000,49997,299950,23333,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x7ff,0x199,0x169,0x607,0x463,0x295,0x295,0x463,0x607,0x169,0x199]),
(13,#[0x1,0x1eee,0x1ef6,0x7fe,0x1fb6,0x1f7c,0x15fe,0x1fea,0xfbe,0x1b7e,0x1ff8,0x1bde,0x1dde]),
(17,#[0x1,0x1df33,0x1adaf,0x1fd8d,0x1e67d,0x11bfd,0x1eaf9,0x13eaf,0xbf5b,0x16bf5,0x1d5f3,0x7d5f,0xff63,0xf99f,0xc6ff,0x1d6d7,0x133ef]),
(19,#[0x7ffff,0x51f48,0x7306a,0x74f20,0x2b4e4,0x2d89c,0x7a60a,0x63156,0xdcb2,0x1ed30,0xcb78,0x4d3b0,0x6a8c6,0x5065e,0x391b4,0x272d4,0x4f2e,0x560ce,0x12f8a]),
(23,#[0x1,0x1aee86,0x56c8bc,0x694cf8,0x626df0,0x49177a,0x78d760,0x4661de,0x795d28,0x3e9e84,0x359746,0x4529fc,0x3f94a2,0x62e9ac,0x21797c,0x14ba9e,0x7b8662,0x6eb1e,0x5ee892,0xfb646,0x1f3296,0x3d136a,0x617758]),
(29,#[0x1fffffff,0xe40421c,0x12a48150,0x8923340,0x8233182,0x99d600,0x7071820,0x1020cb22,0x701602c,0x9c40c84,0x11160a0a,0x240d690,0x1e804a8,0x688054a,0x18452406,0x18092886,0x14a80458,0x54805e0,0x25ac090,0x14141a22,0x84c08e4,0xd01a038,0x1134c102,0x1063838,0x1ae640,0x10633104,0xb31244,0x2a04952,0xe10809c]),
(31,#[0x7fffffff,0x2b4b52aa,0x198e64ce,0xe3aae38,0x1692d0fc,0x2aa6c936,0x44fc0fc8,0x447e22ba,0x5328d758,0x6c19f306,0x58c98d3c,0x4ba58b46,0x2075fae0,0x6940a5be,0x24246fec,0x398f8ce,0x731f19c0,0x37f62424,0x7da50296,0x75fae04,0x62d1a5d2,0x3cb1931a,0x60cf9836,0x1aeb14ca,0x5d447e22,0x13f03f22,0x6c936554,0x3f0b4968,0x1c755c70,0x73267198,0x554ad2d4])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-66) (-3)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-2) 61=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis 62 125=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis 126 189=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis 190 253=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis 254 317=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis 318 381=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis 382 397=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x14 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 184429380094=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-66)) (u:=397) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-3)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤61
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤125
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤189
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤253
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤317
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤381
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
