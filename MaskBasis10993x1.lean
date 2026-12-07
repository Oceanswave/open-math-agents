import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1508389,354063,745585,575684,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x7f,0x29,0x49,0x7,0x61,0x13,0x15]),
(11,#[0x1,0xe7,0x41f,0x4d9,0x355,0x52d,0x34b,0x2ad,0x1b3,0x783,0x671]),
(13,#[0x1,0x113,0x10d,0x1809,0x59,0xa3,0xa41,0x95,0x1141,0x681,0x407,0xc21,0x1221]),
(17,#[0x1,0x1f7cc,0x1fada,0x6ff6,0xfbe6,0x1fec6,0x15f3e,0x1f57c,0x17eb6,0x1b5fa,0xfabe,0x1f3ea,0x18dfe,0x19f7c,0x1bfd8,0x16d7e,0xcfbe]),
(19,#[0x7ffff,0x76688,0x6e2c2,0x12f16,0x6da84,0x1f390,0x5219e,0x2b86c,0x6ca38,0x5d6a,0x56ba0,0x1c536,0x361d4,0x7984a,0x9cf8,0x215b6,0x68f48,0x43476,0x1166e]),
(23,#[0x1,0x2f7449,0x18ba6b,0xf2ba5,0x4694cf,0x29e89b,0x45ee19,0x7c8a53,0x3078d7,0x218d77,0x48c3ed,0x17c42f,0x7423e9,0x37c313,0x6eb185,0x6b1e0d,0x4a513f,0x1877a3,0x591795,0x732963,0x25d4f1,0x565d19,0x122ef5]),
(29,#[0x1fffffff,0x66cff9b,0x15f5e3c7,0x1b3337bb,0x1c8ff89f,0x4b7dbed,0xf3d6d6d,0x1c3e1fb7,0x1fc243ff,0xdead6af,0x11c77cfb,0x1b99de73,0x16f93ed9,0xbaafd57,0xbd56fb5,0xb7daaf5,0x1aafd575,0x6df27db,0x139ee677,0x17cfb8e3,0x1d5ad5ed,0x1ff090ff,0x1b7e1f0f,0xdadaf3d,0xdf6fb49,0x1e47fc4f,0x177b3337,0x18f1ebeb,0x167fcd99]),
(31,#[0x7fffffff,0x6529bb50,0x6d671982,0x1f075526,0x29e3682e,0x6d34724c,0x13bb043e,0x3bcaba02,0x1cc2ac5e,0x41dbac68,0x3da61a70,0x14b967d0,0x21a8fde,0x536d4a26,0x4fcea08c,0x3a8d0f62,0x46f0b15c,0x310573f2,0x6452b6ca,0x7bf15840,0xbe69d28,0xe5865bc,0x1635db82,0x7a354338,0x405d53dc,0x7c20ddc8,0x324e2cb6,0x7416c794,0x64aae0f8,0x4198e6b6,0xadd94a6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10993 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10993 basis (-353) (-290)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10993 basis (-289) (-226)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10993 basis (-225) (-162)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10993 basis (-161) (-98)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10993 basis (-97) (-34)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10993 basis (-33) 30=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10993 basis 31 94=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10993 basis 95 158=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10993 basis 159 222=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10993 basis 223 286=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10993 basis 287 350=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10993 basis 351 414=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10993 basis 415 478=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10993 basis 479 542=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10993 basis 543 606=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10993 basis 607 670=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10993 basis 671 734=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10993 basis 735 744=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10993x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10993 1152588 885371957833=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-353)) (u:=744) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-290)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-226)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-162)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-98)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-34)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤30
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤94
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤158
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤222
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤286
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤350
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤414
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤478
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤542
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤606
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤670
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤734
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
