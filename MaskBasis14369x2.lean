import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2267558,802075,1122898,524271,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x78,0x6a,0x36,0x6c,0x56,0x1e]),
(11,#[0x7ff,0x28b,0xcd,0x629,0x5b,0x37,0x6c1,0x5a1,0x147,0x331,0x515]),
(13,#[0x1fff,0x7f6,0x15be,0x197e,0xdde,0x1ef2,0x1f5c,0xebe,0x13de,0x1eec,0x1fa6,0x1f6a,0x1bf8]),
(17,#[0x1,0xf07b,0x3fc5,0x9b2f,0x152bb,0xe3ad,0x124f7,0x129db,0xcdc7,0x18ecd,0x16e53,0x1bc93,0xd71d,0x1752b,0x1d365,0x8ff1,0x1783d]),
(19,#[0x1,0x692ea,0x6dc64,0x7a38c,0x29e3a,0x5cae8,0x7e8d0,0x11df4,0x48d6e,0x127e6,0x67e48,0x76b12,0x2fb88,0xb17e,0x1753a,0x5c794,0x31c5e,0x263b6,0x57496]),
(23,#[0x7fffff,0x32d8f,0x514a5d,0x2106ef,0x661371,0xb9e31,0x1c5655,0x70459b,0x2d3d03,0x2682dd,0x548f83,0x4c8d69,0x16b133,0x41f12b,0x3b4165,0x40bcb5,0x59a20f,0x2a6a39,0xc79d1,0xec867,0x776085,0x3a528b,0x71b4c1]),
(29,#[0x1fffffff,0x147677cf,0x1d95f8f5,0xf7427ef,0x1fca5d9b,0x9a5fcef,0x6bdfcd5,0xd707fbd,0x1bfbc365,0xbb6c76f,0x175a74df,0x1bcf3f13,0x15f27b9b,0x171f7d17,0x17dded51,0x2adeefb,0x1a2fbe3b,0x167793eb,0x123f3cf7,0x1ecb96bb,0x1db8db75,0x9b0f7f7,0xf7f83ad,0xacfef59,0x1dcfe965,0x166e94ff,0x1df90bbd,0xbc7ea6f,0x1cfb9b8b]),
(31,#[0x1,0x33ccba0d,0x4f4ea0f1,0xec067f5,0x64aa75a9,0x3963e40f,0x14bdf511,0x6072f647,0x3d31ccc9,0x492db9d1,0x5e92285f,0x3ac91765,0x57318ba3,0x459ac3a7,0x7d143a1d,0x425a4f5b,0x5af25a43,0x385c28bf,0x65c359a3,0x45d18ceb,0x26e8935d,0x7a14497b,0xb9db493,0x13338cbd,0x626f4e07,0x8afbd29,0x7027c69d,0x15ae5527,0x2fe60371,0xf0572f3,0x305d33cd])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14369 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14369 basis (-358) (-295)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14369 basis (-294) (-231)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14369 basis (-230) (-167)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14369 basis (-166) (-103)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14369 basis (-102) (-39)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14369 basis (-38) 25=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14369 basis 26 89=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14369 basis 90 153=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14369 basis 154 217=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14369 basis 218 281=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14369 basis 282 345=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 14369 basis 346 409=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 14369 basis 410 473=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 14369 basis 474 501=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14369x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 14369 1722423 1829974396396=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-358)) (u:=501) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-295)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-231)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-167)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-103)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-39)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤25
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤89
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤153
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤217
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤281
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤345
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤409
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤473
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
