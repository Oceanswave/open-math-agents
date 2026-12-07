import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨16410001,629895,152993,93744,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x1,0x32e,0x4f4,0x27c,0x71a,0x4ba,0x5d2,0x58e,0x3e4,0x2f2,0x74c]),
(13,#[0x1fff,0x124,0x418,0x844,0x1c0,0x1402,0x1210,0x212,0x100a,0xe0,0x884,0x608,0x920]),
(17,#[0x1,0x17ccf,0xdafd,0x1637f,0x7df3,0x1f637,0x19f57,0x1e7d5,0x15fad,0xd7eb,0xaf9f,0x1abe7,0x1b1bf,0x13ef9,0x1fb1b,0xfd6d,0x1ccfb]),
(19,#[0x7ffff,0x36a8c,0x4e2d8,0x6756,0x65bc0,0x3a790,0x51396,0x2c86e,0x7d228,0x4197a,0x5e982,0x144be,0x76134,0x69c8a,0x9e5c,0x3da6,0x6ae60,0x1b472,0x3156c]),
(23,#[0x1,0x467b23,0x652c2f,0x19a53b,0x78265d,0x6f4227,0x1387cd,0x439dd1,0x3e9159,0x41da8f,0x2cae35,0xb5ae9,0x175ad1,0x2c7535,0x715b83,0x1a897d,0xbb9c3,0x33e1c9,0x6442f7,0x3a641f,0x5ca599,0x7434a7,0x44de63]),
(29,#[0x1fffffff,0x8923340,0x7071820,0x9c40c84,0x1e804a8,0x18092886,0x25ac090,0xd01a038,0x1ae640,0x2a04952,0xe40421c,0x8233182,0x1020cb22,0x11160a0a,0x688054a,0x14a80458,0x14141a22,0x1134c102,0x10633104,0xe10809c,0x12a48150,0x99d600,0x701602c,0x240d690,0x18452406,0x54805e0,0x84c08e4,0x1063838,0xb31244]),
(31,#[0x7fffffff,0x53e8b30c,0x670fa8d0,0x1d4067f2,0x6c6a51aa,0x2c43f60e,0x16b77504,0x63f07642,0x39a16ccc,0x496d9d18,0x5db4205e,0x2ed94564,0x17398a3a,0x4794cb86,0x3d1eba04,0x4a1b4b78,0x1ed2d852,0x205d78bc,0x61d329e2,0x5c519ce8,0x26a29b74,0x7a042dba,0x18b9b692,0x3336859c,0x426e0fc6,0x20aeed68,0x706fc234,0x558a5636,0x4fe602b8,0xb15f0e6,0x30cd17ca])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13697 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13697 basis (-324) (-261)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13697 basis (-260) (-197)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13697 basis (-196) (-133)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13697 basis (-132) (-69)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13697 basis (-68) (-5)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13697 basis (-4) 59=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13697 basis 60 78=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13697x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13697 1603017 832021422472=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-324)) (u:=78) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-261)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-197)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-133)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-69)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-5)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤59
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
