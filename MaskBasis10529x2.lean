import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1251067,640307,892920,78307,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x7f,0x26,0x1c,0x4a,0x52,0x38,0x64]),
(11,#[0x7ff,0x651,0x383,0x1a3,0xad,0x343,0x42d,0x351,0x459,0x41d,0xa7]),
(13,#[0x1fff,0x1fd8,0x1bea,0x1fb2,0x1e6e,0xbde,0xfae,0x1d7c,0x1ef4,0x1d9e,0x137e,0x15f6,0x6fe]),
(17,#[0x1ffff,0xf55e,0x13bdc,0x3bee,0x1d3f2,0x1e6ec,0x156f6,0x169fc,0x1fd86,0x186fe,0xfe5a,0x1bdaa,0xdd9e,0x13f2e,0x1df70,0xef72,0x1eabc]),
(19,#[0x1,0x11d3d,0x1257b,0x2de61,0x135c7,0x2945f,0x49e2b,0x76307,0x170b7,0x6e991,0x9977,0x6d0e9,0x60c6f,0x54793,0x7a295,0x63ac9,0x67b5,0x5ea49,0x3cb89]),
(23,#[0x7fffff,0x580d6b,0x739445,0x14ce8b,0x3a1a93,0x683bd,0x5660e5,0x2d1587,0x4ec907,0x684799,0x56dd1,0x1c3e45,0x227c39,0xbb6a1,0x19e217,0x609373,0x61a8b5,0x27066b,0x3dc161,0x49585d,0x517329,0x2229cf,0x56b01b]),
(29,#[0x1,0x1f1e5fcb,0x1bfd5ae5,0x1ff6629f,0x1b6efe99,0xd29fb7f,0x1eaee9f5,0xdfabdab,0x1f7ce3e3,0xef27f6d,0x17cd375f,0x38f7bfb,0x1ee377b3,0x185fed5f,0x7dbee67,0x199df6f9,0x1eadfe87,0x137bb1df,0x17f7bc71,0x1ebb2cfb,0xdbf93dd,0x11f1cfbf,0x156f57ed,0xbe5dd5f,0x1fb7e52d,0x65fddb7,0x1e519bff,0x9d6aff7,0x14fe9e3f]),
(31,#[0x1,0x42cfa32d,0x640da4fb,0x1d92e3d1,0x6c3055e7,0x16c6e60f,0x56a7d309,0x67385257,0x39b15e15,0x297d5d81,0x563ca07d,0xff81467,0x732d886b,0x4556cb99,0x392e1b95,0x48d16bd9,0x1bd68b13,0x29d8749d,0x19d36aa3,0x5611b4cf,0x66281ff1,0x3e053c6b,0x1babe95,0x287a8d9d,0x6a4a1ce7,0x10cbe56b,0x70676369,0x67aa0c37,0xbc749b9,0x5f25b027,0x34c5f343])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10529 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10529 basis (-727) (-664)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10529 basis (-663) (-600)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10529 basis (-599) (-536)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10529 basis (-535) (-472)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10529 basis (-471) (-408)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10529 basis (-407) (-344)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10529 basis (-343) (-280)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10529 basis (-279) (-216)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10529 basis (-215) (-152)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10529 basis (-151) (-88)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10529 basis (-87) (-24)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10529 basis (-23) 40=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10529 basis 41 104=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10529 basis 105 168=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10529 basis 169 232=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10529 basis 233 296=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10529 basis 297 360=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10529 basis 361 424=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10529 basis 425 488=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10529 basis 489 552=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10529 basis 553 616=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10529 basis 617 680=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10529 basis 681 744=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10529 basis 745 808=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10529 basis 809 872=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10529 basis 873 936=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10529 basis 937 1000=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10529 basis 1001 1014=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10529x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10529 1080390 901141553604=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-727)) (u:=1014) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-664)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-600)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-536)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-472)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-408)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-344)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-280)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-216)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-152)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-88)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-24)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤40
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤104
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤168
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤232
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤296
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤360
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤424
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤488
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤552
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤616
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤680
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤744
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤808
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤872
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤936
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤1000
  · exact zone_clear z26 (by omega) h26
  exact zone_clear z27 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
