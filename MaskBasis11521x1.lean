import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1278553,391366,1195717,1110,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x1,0x674,0x792,0x1f2,0x3ac,0x74a,0x52e,0x35c,0x4f8,0x49e,0x2e6]),
(13,#[0x1fff,0x1f63,0x1ead,0xcbf,0xef3,0x197b,0x7d7,0x1af9,0x17a7,0x13dd,0x1f4d,0xd5f,0x11bf]),
(17,#[0x1ffff,0x1dee4,0xfcba,0x1ed56,0x6fec,0x13f96,0x1bb3c,0x1f70e,0x15e7a,0x179ea,0x1c3be,0xf376,0x1a7f2,0xdfd8,0x1aade,0x174fc,0x9dee]),
(19,#[0x1,0x43c6b,0x214ef,0x7ca0b,0xd477,0x2d969,0x6aa4d,0x1b197,0x1f37,0x16799,0x19e69,0x6cf81,0x698d9,0x32557,0x169b5,0x6e2b1,0x5053f,0x77285,0x563c3]),
(23,#[0x1,0x3e5c26,0x5aac36,0xaede8,0x728d9c,0x21673e,0x51dce8,0x4dbd6,0x7b49d0,0x6d8ea2,0x1d077c,0x476a4e,0x7256e2,0x3ee0b8,0x4571b6,0xb92de,0x6bdb20,0x173b8a,0x7ce684,0x39b14e,0x17b750,0x6c355a,0x643a7c]),
(29,#[0x1fffffff,0x1e4fb66d,0xfb496fb,0x1edf87c3,0x3be7dc7,0xbebc78f,0xab7daaf,0x666f77b,0x157b7ab5,0x1fff090f,0x123fe27f,0xfd575d5,0x13666cff,0x73dccef,0x15b5b5e7,0x19eb6b6b,0x1dccef39,0x1fcd99b3,0xaebaafd,0x1f91ff13,0x1c243fff,0xb57b7ab,0x17bbd999,0x1d56fb55,0x1c78f5f5,0x18ef9f71,0x10f87edf,0x17da4b7d,0xd9b7c9f]),
(31,#[0x1,0x2f39d168,0x59ab1ec2,0x270fee22,0x23d6d88e,0x6a24bbc6,0x5c7e04ae,0xafb3a38,0x594ae27c,0x4e93ed0c,0x6dcd5834,0x4da5479c,0x22b06efc,0x5a419f2e,0x5ccafca,0x1bac616e,0x768635d8,0x53f533a0,0x74f9825a,0x3f760d44,0x39e2a5b2,0x2c1ab3b6,0x30b7c972,0x3e47529a,0x1c5cdf50,0x75207e3a,0x63dd2456,0x711b6bc4,0x4477f0e4,0x4378d59a,0x168b9cf4])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-339) (-276)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-275) (-212)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-211) (-148)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-147) (-84)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis 45 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis 109 172=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis 173 236=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis 237 300=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis 301 364=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis 365 428=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis 429 492=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 493 556=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 557 620=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 621 684=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11521 basis 685 748=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11521 basis 749 812=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11521 basis 813 876=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11521 basis 877 940=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11521 basis 941 1004=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11521 basis 1005 1036=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 513873689130=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-339)) (u:=1036) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-276)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-212)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-148)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-84)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-20)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤44
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤108
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤172
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤236
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤300
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤364
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤428
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤492
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤556
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤620
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤684
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤748
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤812
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤876
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤940
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤1004
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
