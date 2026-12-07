import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2794967,113152,634215,228713,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x7ff,0x2d1,0x18b,0x4a3,0x6d,0x307,0x60d,0x361,0x453,0x519,0xb5]),
(13,#[0x1,0x63,0x1405,0x2d,0x891,0x1031,0x451,0x289,0x303,0x245,0xd01,0x80b,0x1181]),
(17,#[0x1,0x1b5fa,0x1f7cc,0xfabe,0x1fada,0x1f3ea,0x6ff6,0x18dfe,0xfbe6,0x19f7c,0x1fec6,0x1bfd8,0x15f3e,0x16d7e,0x1f57c,0xcfbe,0x17eb6]),
(19,#[0x7ffff,0x3b09a,0xe9e4,0x2368e,0x15e98,0x5833a,0x4c0f6,0x28fa4,0x4636a,0x22b4e,0x72d44,0x56c62,0x25f14,0x6f032,0x5cc1a,0x197a8,0x716c4,0x27970,0x590dc]),
(23,#[0x7fffff,0x10d0bf,0x245f7,0x68f249,0x115d35,0x10d567,0x2c90eb,0x20f0ed,0x530733,0x5f2a11,0x1314b7,0x632f11,0x8f4c7,0x6d28c9,0x854fb,0x4ce0cb,0x370f05,0x570935,0x66ab09,0x2cba89,0x124f17,0x6fa241,0x7d0b09]),
(29,#[0x1fffffff,0xccd9ff3,0x3d7d78f,0x1bbd999b,0x113fc8ff,0x16fb496f,0xb6b6bcf,0x1e1fb7e1,0x18487fff,0x17ab5abd,0x18e3be7d,0x7b99de7,0x166df27d,0xabaeabf,0xfb55eab,0x155eab7d,0x1f55d755,0xf93ed9b,0x19ee6779,0xf9f71c7,0xf56b57b,0x1fff8487,0x1fb7e1f,0x1cf5b5b5,0x1da4b7db,0x1fc4ff23,0x16666f77,0x1c7afaf1,0x13fe6ccd]),
(31,#[0x1,0x693338cb,0x2dc25a4f,0x323e072f,0x19e6b05d,0x6da498b9,0xa1d0efd,0x25efa889,0x4782b979,0x6fd0a24b,0x69e2cd61,0x103dcb1f,0xdc57f3,0x224d7537,0x4c62e8eb,0x12a9d6a7,0x656b9549,0x57174633,0x6caeb245,0x4fea3b01,0x78d3bc09,0x6b34797,0x52450bf7,0x1e9d41e3,0x1115f7a5,0x3f70b851,0x1d1925b7,0x3a0d6799,0x74e07c4d,0x725a43b5,0x531ccc97])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12161 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12161 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12161 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12161 basis 45 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12161 basis 109 172=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12161 basis 173 236=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12161 basis 237 300=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12161 basis 301 364=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12161 basis 365 428=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12161 basis 429 467=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12161x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12161 1341077 1498983566266=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-83)) (u:=467) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-20)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤44
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤108
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤172
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤236
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤300
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤364
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤428
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
