import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2809959,674548,483151,254374,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x7ff,0x76,0x516,0xda,0x334,0x728,0x14e,0x2cc,0x5b0,0x68a,0x6e0]),
(13,#[0x1,0x1fab,0xeef,0xf9f,0x16f7,0x1b6f,0x3ff,0x1ff1,0x1db7,0x1bdb,0x1e7d,0x1ddd,0x157f]),
(17,#[0x1ffff,0x174fc,0xdfd8,0xf376,0x179ea,0x1f70e,0x13f96,0x1ed56,0x1dee4,0x9dee,0x1aade,0x1a7f2,0x1c3be,0x15e7a,0x1bb3c,0x6fec,0xfcba]),
(19,#[0x7ffff,0x54b34,0x72718,0x1d570,0x7a1c2,0x264d6,0x13f22,0x7524a,0x3f884,0x69cb0,0xd396,0x211fc,0x524ae,0x44fc8,0x6b264,0x4385e,0xeab8,0x18e4e,0x2cd2a]),
(23,#[0x7fffff,0x425f45,0x751833,0x1c24f3,0x6a2707,0x474693,0x12f50d,0xbc553,0x3d881d,0x25d989,0x346b25,0x5f10c9,0x1308fb,0x24d62d,0x119ba5,0x3811bd,0x4aa3d1,0x30af49,0x4962e3,0x60e457,0x4f2439,0x4c18af,0x22fa43]),
(29,#[0x1fffffff,0x1ebb3bc9,0xfe77a69,0x1dfe0eb5,0x17eeb4e9,0x1d4debc7,0xadeefb1,0xf7ba13f,0xdbaf6e3,0x1ef0d977,0x1ecdd29f,0x1a2f71f7,0x1677cfa3,0x191f9e7b,0x6a9af7f,0x1fbd6559,0x179e7e27,0x117cfb9b,0x1be3bd17,0x1e52ecdf,0x1ba6c3df,0x11dbd76d,0x1f2177bd,0x37dded5,0x18f5ecaf,0x5cb5dfb,0xb5c1fef,0x597b9fd,0x4f7375f]),
(31,#[0x1,0x1693d6e1,0x533cd60b,0x6877e8a1,0x731e0ae5,0x62cd61d3,0x7cc06e2b,0xc5d1d73,0x2a4e56b9,0x32bac917,0x3c09f1a7,0x692285fb,0x3ef4a445,0x39d1925b,0x1f137a7,0x17a63999,0x199c65e9,0x65ec8f81,0x5a498b9d,0x22252f7d,0x5fa14497,0x658f903d,0x68935d4d,0x1d6a7255,0x4eb8ba31,0x5476033f,0x4b86b347,0x275078cf,0x517ee17,0x506b3ccb,0x76bc969])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-584) (-521)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-520) (-457)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-456) (-393)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-392) (-329)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-328) (-265)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-264) (-201)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis (-200) (-137)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis (-136) (-73)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis (-72) (-9)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis (-8) 55=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis 56 119=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis 120 183=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis 184 247=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 248 311=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 312 375=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 376 418=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x10 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 150430945956=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-584)) (u:=418) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-521)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-457)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-393)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-329)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-265)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-201)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-137)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-73)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-9)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤55
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤119
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤183
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤247
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤311
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤375
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
