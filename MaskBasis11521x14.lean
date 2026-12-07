import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3588261,1195717,391366,104455,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x1,0x65c,0x3d2,0x3e2,0x1ae,0x752,0x4ae,0x758,0x47c,0x4bc,0x3a6]),
(13,#[0x1fff,0x1e37,0xfb5,0x14df,0x7bb,0x1de9,0x19d7,0x1ae7,0x5ef,0x1779,0x1ecb,0xb7d,0x1b1f]),
(17,#[0x1ffff,0x193bd,0x1e5d3,0xded5,0x1fb0d,0x9fcb,0x79bb,0x1dc3b,0x1aaf3,0x13d57,0x170ef,0x17679,0x14fe5,0xc37f,0xaded,0x12e9f,0xf727]),
(19,#[0x1,0x3ac78,0xbdca,0x4fe82,0x158ee,0x69b52,0x64aae,0x3a636,0x767c,0x3499e,0x7992c,0x3e6e0,0x6c65c,0x75526,0x4ad96,0x771a8,0x417f2,0x53bd0,0x1e35c]),
(23,#[0x1,0x4c874f,0x35b0d5,0x540bdb,0xa739b,0x6684f9,0x677145,0x2f6c83,0x5c96f,0x34571b,0x387dc1,0x5c5c95,0x293a3b,0x3be1d,0x58ea2d,0x7693a1,0x4136f5,0x228ee7,0x1f2167,0x59ce51,0x5bd02b,0x2b0dad,0x72e133]),
(29,#[0x1fffffff,0x1db36f93,0x1edf692d,0xdf87c3f,0x1ee38ef9,0x1d7d78f1,0x17daaf55,0x1bd999bd,0xaf6f56b,0x1090ffff,0x1fc8ff89,0x1aaebaaf,0xcff9b33,0x19cf733b,0xb6bcf5b,0x16bcf5b5,0x1733bce7,0x13367fcd,0x1d575d57,0x47fc4ff,0x1fffc243,0x15abdbd5,0xf6666f7,0xabd56fb,0x3c7afaf,0x7dc71df,0x1f0f87ed,0xd25bedf,0x127db36f]),
(31,#[0x1,0x42d1739e,0x350de356,0x39223bf8,0x5e2711b6,0x2456c7ba,0xfc75d48,0x737d40e2,0x23a94d3e,0xb7c9726,0x5835676c,0x4e78a96c,0x11fbb06a,0x2d74f982,0x3a0a7ea6,0x6bb1da18,0x185b8dd6,0x657e505c,0x419f2eb4,0x560ddf88,0x36951e72,0x36e6ac1a,0x64e93ed0,0x7cb295c4,0x4702bece,0x12bae3f0,0x5de36a24,0x6d88e47a,0x1fdc449c,0x6ac7b0ac,0x79ce8b42])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-1036) (-973)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-972) (-909)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-908) (-845)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-844) (-781)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-780) (-717)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-716) (-653)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis (-652) (-589)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis (-588) (-525)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis (-524) (-461)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis (-460) (-397)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis (-396) (-333)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis (-332) (-269)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis (-268) (-205)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis (-204) (-141)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis (-140) (-77)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis (-76) (-13)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11521 basis (-12) 51=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11521 basis 52 115=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11521 basis 116 179=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11521 basis 180 243=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11521 basis 244 307=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11521 basis 308 339=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x14 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 652812570278=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1036)) (u:=339) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-973)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-909)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-845)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-781)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-717)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-653)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-589)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-525)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-461)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-397)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-333)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-269)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-205)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-141)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-77)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-13)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤51
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤115
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤179
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤243
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤307
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
