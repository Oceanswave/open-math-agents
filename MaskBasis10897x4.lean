import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2758013,45033,467993,71708,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0xd,0x13,0x13,0xd]),
(7,#[0x7f,0x4c,0x70,0x54,0x2a,0xe,0x32]),
(11,#[0x7ff,0x585,0x239,0x545,0x5c1,0x4c5,0x233,0x3b,0x22b,0x1c5,0x21b]),
(13,#[0x1fff,0x1ae7,0x1e37,0x5ef,0xfb5,0x1779,0x14df,0x1ecb,0x7bb,0xb7d,0x1de9,0x1b1f,0x19d7]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x5e823,0x22e8d,0x1c49b,0x4c0db,0x66171,0x6b47,0x3948b,0x25b45,0x1e9d,0x39781,0x22da5,0x5129d,0x62d61,0xe867,0x5b033,0x59239,0x31745,0x4417b]),
(23,#[0x1,0x227de8,0x595c6a,0x2fa6a2,0x729666,0xbf296,0x1cee8c,0x68975a,0x3e1c96,0x6389bc,0x4cbbe,0x1f076a,0x56e0f8,0x7dd320,0x3d91c6,0x69387c,0x5ae916,0x317738,0x694fd0,0x66694e,0x4565f4,0x563a9a,0x17be44]),
(29,#[0x1,0x5a0310b,0x58b2045,0x1104ea9,0x48a1239,0x1004c8b5,0x105c4c41,0xca10195,0x1860761,0x820e217,0x18404593,0x1a21081b,0x18509a81,0x14a3e01,0x2836119,0x621b051,0x1f14a1,0x564287,0x16042117,0x12688087,0x1a11c105,0x1b81861,0xa60214d,0x8c8e83,0xb44c803,0x7121449,0x55c8221,0x8813469,0x14230169]),
(31,#[0x7fffffff,0x1d592a17,0x6e62397,0x2c4b155d,0x42de93d,0x9174ced,0x9b131db,0x7809e68b,0x54610df3,0x471f1271,0x10d2567b,0x32ed28c9,0x583db47,0x55e87485,0x7e9440c7,0x60be8e45,0x22717d07,0x6302297f,0x212e17ab,0x62dbc1a1,0x1314b74d,0x5e6a4b09,0xe48f8e3,0x4fb0862b,0x5167901f,0x5b8c8d91,0x3732e891,0x3c97b421,0x3aa8d235,0x69c46761,0x68549ab9])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-46) 17=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis 18 81=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis 82 145=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis 146 209=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis 210 273=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis 274 337=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis 338 401=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis 402 465=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis 466 479=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x4 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 120774171722=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-46)) (u:=479) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤17
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤81
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤145
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤209
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤273
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤337
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤401
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤465
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
