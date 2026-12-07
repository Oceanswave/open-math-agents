import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨86360927,1337139,32533,29778,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x19,0xb,0x15,0x7]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x1,0x19d,0x179,0x647,0x563,0x695,0x297,0x46b,0x627,0x1e9,0x399]),
(13,#[0x1,0xa82,0x226,0x18a,0x434,0x268,0x4e,0x1c80,0x590,0xb08,0x1460,0x1910,0x1054]),
(17,#[0x1,0x19b8e,0x1e0f6,0x14edc,0xff14,0x9ef2,0xd97a,0x1d6b8,0x12bba,0x17752,0x75ae,0x17a6c,0x13de4,0xa3fc,0xedca,0x1bc1e,0x1c766]),
(19,#[0x7ffff,0x70ba1,0x7e409,0x1e525,0x2aac3,0x342d5,0x12e93,0x71863,0x4d88d,0x8cf3,0x4f311,0x311b3,0x4618f,0x49749,0x2b42d,0x43555,0x24a79,0x1027f,0x5d0f]),
(23,#[0x7fffff,0x3cf421,0x1aa4ab,0x4be981,0x12cccd,0x28615f,0x61caa9,0x44ba47,0x5258f1,0x790c27,0x9917d,0x76237,0x6c46e1,0x3e8991,0x64309f,0xf1a4b,0x625d23,0x155387,0x7a8615,0x333349,0x197d3,0x552559,0x42f3d]),
(29,#[0x1,0x2990147,0x231a1d,0x110e084d,0x1442179,0x10402f23,0x84812f1,0xb036083,0x40995c1,0x16444251,0xc558405,0x624947,0x304d701,0x1412a261,0x1628402d,0xd00851b,0x191520b,0x3ac831,0x18a49181,0x8086a8d,0x290889b,0xea6409,0x1041b035,0x3d20485,0x113d0083,0x7a108a1,0xc841c23,0xe163101,0x18a02651]),
(31,#[0x7fffffff,0x359c660b,0x1e3682e5,0x6ec10f89,0x42ac5e39,0x1869c1ed,0x28fde043,0x282327e7,0x315c8de1,0x5b2b2295,0x52817cd3,0x608b1aed,0x5c80baa7,0x59927165,0xc955c1f,0x56eca53,0x4a5376a1,0x783aa931,0x268e499b,0x655d013b,0x3758d107,0x4b3e814b,0x2944d4db,0x7b13a8d,0x67e4c415,0x4207bf15,0x37839619,0x1c7a3543,0x11f08377,0x27416c79,0x506639ad])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14177 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14177 basis (-622) (-559)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14177 basis (-558) (-495)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14177 basis (-494) (-431)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14177 basis (-430) (-367)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14177 basis (-366) (-303)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14177 basis (-302) (-239)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14177 basis (-238) (-175)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14177 basis (-174) (-111)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14177 basis (-110) (-47)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14177 basis (-46) 15=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14177x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 14177 1688015 546091432118=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-622)) (u:=15) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-559)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-495)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-431)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-367)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-303)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-239)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-175)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-111)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-47)
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
