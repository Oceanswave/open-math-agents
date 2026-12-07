import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1562547,203501,930624,368933,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0xc,0x12,0x12,0xc]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x4bc,0x758,0x752,0x3e2,0x65c,0x3a6,0x47c,0x4ae,0x1ae,0x3d2]),
(13,#[0x1fff,0x13af,0xc7f,0xf4f,0x17d5,0x1767,0x12fd,0xfd3,0x19bb,0xafb,0x1cbd,0x1f8d,0x1d73]),
(17,#[0x1,0xf99f,0x16bf5,0x11bfd,0x1df33,0xc6ff,0x1d5f3,0x1eaf9,0x1adaf,0x1d6d7,0x7d5f,0x13eaf,0x1fd8d,0x133ef,0xff63,0xbf5b,0x1e67d]),
(19,#[0x7ffff,0x3915a,0x1b964,0x636a8,0x13cb8,0x48a3e,0x6c4e2,0x607b4,0x65ea,0x3ab06,0x60d5c,0x57a60,0x2de06,0x47236,0x7c512,0x1d3c8,0x156c6,0x269d8,0x5a89c]),
(23,#[0x7fffff,0x6238cb,0x68584f,0x372629,0x689077,0xdf2a1,0x1e2e49,0x698399,0x289597,0x3c3b5,0x4e6ab,0x121d6b,0x56b849,0x556721,0x2dc3c1,0x69a915,0x19c197,0x127479,0x54fb1,0x6e0917,0x1464ed,0x721a17,0x531c47]),
(29,#[0x1fffffff,0x13bf8a6f,0x86e3eff,0x1e4fca7d,0x754f7f5,0x1f47a73b,0x1ae497fb,0x3ef64ef,0x15bddd93,0x1edfb351,0xebd85ef,0x1576797d,0xb37f5c7,0x1c75b6e7,0x143af6fd,0xfdbd70b,0x19db6b8f,0x18ebfb35,0xfa79bab,0x1de86f5d,0x2b37edf,0x126eef6b,0x1dc9bdf1,0x17fa49d7,0x173978bf,0xbfbcab9,0xf94fc9f,0x1fdf1d85,0x1d947f73]),
(31,#[0x1,0x45cdf503,0x7533a0a7,0x55834db9,0x6e224e1f,0x3c4e236d,0x3273c54b,0x6b4833e5,0x38fc095d,0x51739e85,0xea534f9,0x46bb1da1,0x5a193a4f,0x58566ac7,0x2d8f7491,0xfdd8351,0xac1bbf1,0x92ef1b5,0x63566a1b,0x725c985b,0x5b8dd63,0x1f2ca571,0x2179ce8b,0x3a903f1d,0x27cc12d7,0x52a3ce4d,0x36c4723d,0x78724477,0x1db2c1ab,0x6505ccaf,0x40afb3a3])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-176) (-113)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-112) (-49)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-48) 15=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis 16 79=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis 80 143=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis 144 207=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis 208 271=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis 272 335=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis 336 399=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis 400 463=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis 464 527=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis 528 591=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis 592 655=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 656 719=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 720 783=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 784 806=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x6 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 39468552915=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-176)) (u:=806) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-113)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-49)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤15
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤79
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤143
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤207
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤271
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤335
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤399
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤463
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤527
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤591
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤655
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤719
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤783
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
