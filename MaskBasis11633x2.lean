import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨168172627,817674,9329,6571,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x1,0x1c7,0x3f,0x4cd,0x555,0x5a5,0x25b,0x2ab,0x333,0x7c1,0x639]),
(13,#[0x1,0x1228,0xc60,0x606,0x1680,0x1144,0xb4,0xb40,0x8a2,0x5a,0x1818,0x18c,0x512]),
(17,#[0x1ffff,0xdfd8,0x179ea,0x13f96,0x1dee4,0x1aade,0x1c3be,0x1bb3c,0xfcba,0x174fc,0xf376,0x1f70e,0x1ed56,0x9dee,0x1a7f2,0x15e7a,0x6fec]),
(19,#[0x7ffff,0x7f108,0x3aae0,0x326b2,0x4fc88,0x4e31c,0x4e586,0x6952c,0x24aea,0xbd0e,0x70bd0,0x57524,0x34a96,0x61a72,0x38c72,0x113f2,0x4d64c,0x755c,0x108fe]),
(23,#[0x1,0x63db0c,0x6d0af2,0x5a2676,0x6cf704,0x47ee42,0x369d1c,0x33e750,0x3da0ba,0x15d8f8,0x743aac,0x4b94da,0x5b29d2,0x355c2e,0x1f1ba8,0x5d05bc,0xae7cc,0x38b96c,0x4277e2,0x20ef36,0x6e645a,0x4f50b6,0x30dbc6]),
(29,#[0x1,0x884ab9,0x10464741,0x1820ba11,0x181590a1,0x16119141,0xf442103,0x103b0861,0xb004c8b,0xc8114b1,0x9a1180b,0x4289271,0x6a98085,0x8808793,0x8403e29,0x51f0085,0x12784045,0x8406559,0x3924509,0x14062165,0x34a204d,0x144c8035,0x1843703,0x102108bd,0xa2621b,0x1426a07,0x2174107,0xb89883,0x7548441]),
(31,#[0x1,0x2c917657,0x1db49317,0x6a0f19e9,0x43a78b35,0x607c4de9,0x29c954eb,0x384b49eb,0x604f8d3b,0x17bea225,0x38517ee1,0x406e2bf9,0x1992f4c7,0x1d717463,0x1ac174cf,0x77a48a17,0x685125ef,0x732e8359,0x462e8eb9,0x632f4999,0x1fd47603,0x77e8a1d,0x24457de9,0x5cb1f207,0x5792d21d,0x572a9395,0x17b23e07,0x2cd1e5c3,0x1798f057,0x68c92db9,0x6a6e8935])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11633 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11633 basis (-688) (-625)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11633 basis (-624) (-561)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11633 basis (-560) (-497)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11633 basis (-496) (-433)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11633 basis (-432) (-369)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11633 basis (-368) (-305)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11633 basis (-304) (-241)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11633 basis (-240) (-177)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11633 basis (-176) (-113)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11633 basis (-112) (-49)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11633 basis (-48) 7=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11633x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 11633 1254693 293960002232=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-688)) (u:=7) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-625)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-561)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-497)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-433)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-369)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-305)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-241)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-177)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-113)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-49)
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
