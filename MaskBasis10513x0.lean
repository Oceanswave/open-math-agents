import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6465027,865987,164128,116443,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xd,0x13,0x13,0xd]),
(7,#[0x7f,0x4a,0x64,0x1c,0x38,0x26,0x52]),
(11,#[0x1,0x1f1,0x52b,0x497,0x665,0x38d,0x31d,0x267,0x693,0x54b,0xf9]),
(13,#[0x1fff,0xf7a,0x17ec,0x1abe,0x1cfa,0x18fe,0xf76,0x1bbc,0x1fc6,0x17ce,0x1f56,0xdfa,0x17bc]),
(17,#[0x1,0xdafd,0x7df3,0x19f57,0x15fad,0xaf9f,0x1b1bf,0x1fb1b,0x1ccfb,0x17ccf,0x1637f,0x1f637,0x1e7d5,0xd7eb,0x1abe7,0x13ef9,0xfd6d]),
(19,#[0x1,0x4b574,0x31db2,0x798e2,0x1e52e,0x45d4e,0x2fc2c,0x5f710,0x12ed6,0x7e48c,0x3127e,0x6b748,0x8efa,0x343f4,0x72ba2,0x74a78,0x4719e,0x4db8c,0x2ead2]),
(23,#[0x7fffff,0x24b55a,0x1931ce,0x47338a,0x3d25e,0x3ae0f0,0x256a4e,0x68aea2,0x41bf6,0x31233e,0xadda8,0x3e4c32,0x4c327c,0x15bb50,0x7cc48c,0x6fd820,0x457516,0x7256a4,0xf075c,0x7a4bc0,0x51cce2,0x738c98,0x5aad24]),
(29,#[0x1fffffff,0x19dfc537,0x1a1b8fbf,0x17c9f94f,0xa754f7f,0x1bfa3d39,0x1deb925f,0x1bc7dec9,0x1275bddd,0x151f6fd9,0xf7baf61,0x5f6aecf,0xb8eb37f,0x16e7e3ad,0x1b7ed0eb,0x15c2dfb7,0xd71f9db,0x1fb35c75,0x1cdd5be9,0x1bd77bd,0x6fdbe2b,0xeef6b93,0x4def8f7,0x1e9275ef,0x72f17f7,0x1fbcab95,0x1ca7e4fb,0x1f7c7617,0x1b28fee7]),
(31,#[0x1,0x2cf32e83,0xcf4ea0f,0x6a3b019f,0x54e4aa75,0x1ee58f9,0x28894bdf,0x6c8f81cb,0x6664bd31,0x373a324b,0x1142fde9,0x122ecaeb,0x18c5d1d7,0x335874f1,0x68a1d0ef,0x4b49eb7,0x6d792d21,0x770b8517,0xf2e1acd,0x6b8ba319,0x57537449,0x17bf4289,0x524c5ced,0xcbd2667,0x5381f137,0x7bd29115,0x1f1a7781,0x2e55272b,0x7980dc57,0x70572f31,0x4174cf35])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10513 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10513 basis (-988) (-925)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10513 basis (-924) (-861)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10513 basis (-860) (-797)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10513 basis (-796) (-733)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10513 basis (-732) (-669)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10513 basis (-668) (-605)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10513 basis (-604) (-541)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10513 basis (-540) (-477)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10513 basis (-476) (-413)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10513 basis (-412) (-349)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10513 basis (-348) (-285)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10513 basis (-284) (-221)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10513 basis (-220) (-157)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10513 basis (-156) (-93)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10513 basis (-92) (-29)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10513 basis (-28) 35=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10513 basis 36 99=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10513 basis 100 163=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10513 basis 164 187=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10513x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10513 1077928 140547607926=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-988)) (u:=187) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-925)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-861)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-797)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-733)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-669)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-605)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-541)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-477)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-413)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-349)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-285)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-221)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-157)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-93)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-29)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤35
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤99
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤163
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
