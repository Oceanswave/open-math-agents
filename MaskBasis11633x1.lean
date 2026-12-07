import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1919016,9329,817674,549457,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x7f,0xe,0x54,0x4c,0x32,0x2a,0x70]),
(11,#[0x1,0x39c,0x1f8,0x666,0x56a,0x696,0x696,0x56a,0x666,0x1f8,0x39c]),
(13,#[0x1,0x891,0x303,0x1181,0x2d,0x289,0x80b,0x1405,0x451,0xd01,0x63,0x1031,0x245]),
(17,#[0x1ffff,0x37f6,0x1579e,0xb4fe,0x1c9de,0x16f6a,0x77dc,0x1d9e6,0x1f974,0xba7e,0x19e6e,0xefb8,0x15bda,0x1ee4e,0x1fcb4,0x1e7aa,0x1bfb0]),
(19,#[0x7ffff,0x8fe2,0x55c0e,0x4c9ac,0x2227e,0x718e4,0x34e58,0x52cd2,0x495d4,0x1c2f4,0x2f438,0x2ba92,0x4b34a,0x1a72c,0x2718e,0x7e444,0x35932,0x703aa,0x47f10]),
(23,#[0x1,0x436f19,0x750b69,0x1916b7,0x6f3641,0x5f8a13,0x16c717,0x730573,0x3cba0b,0x20f8dd,0x66ab85,0x2d94e9,0x1729b5,0x21d567,0x3b1f05,0x505d3d,0x4ea0cf,0x68e369,0x4851fb,0x26cf7,0x6d6899,0x16d0af,0x18f6c3]),
(29,#[0x1,0x9d52110,0x60b8988,0x3885d04,0xe1426a,0x10d82898,0x117b0210,0x1b818610,0x1006b44c,0x110268d2,0xc42cb40,0x922848e,0x80cab28,0x13c2022c,0xa3e010a,0x14201f14,0xd1010f2,0x5354c04,0x1c485124,0xb4d08c,0x12c59022,0xc8b5802,0x2186076,0x21037a2,0x64506c2,0x1590a1c0,0x82e8470,0x4647418,0x2212ae4]),
(31,#[0x1,0x68935d4d,0x39d1925b,0x731e0ae5,0x4b86b347,0x65ec8f81,0x2a4e56b9,0x76bc969,0x658f903d,0x3ef4a445,0x6877e8a1,0x5476033f,0x199c65e9,0xc5d1d73,0x506b3ccb,0x5fa14497,0x692285fb,0x533cd60b,0x4eb8ba31,0x17a63999,0x7cc06e2b,0x517ee17,0x22252f7d,0x3c09f1a7,0x1693d6e1,0x1d6a7255,0x1f137a7,0x62cd61d3,0x275078cf,0x5a498b9d,0x32bac917])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11633 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11633 basis (-7) 56=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11633 basis 57 120=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11633 basis 121 184=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11633 basis 185 248=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11633 basis 249 312=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11633 basis 313 376=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11633 basis 377 440=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11633 basis 441 504=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11633 basis 505 568=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11633 basis 569 632=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11633 basis 633 688=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11633x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11633 1254693 460079547292=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-7)) (u:=688) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤56
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤120
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤184
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤248
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤312
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤376
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤440
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤504
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤568
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤632
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
