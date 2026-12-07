import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1156292,748949,753515,250673,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x7f,0x15,0x13,0x61,0x7,0x49,0x29]),
(11,#[0x7ff,0x629,0x6c1,0x331,0x28b,0x5b,0x5a1,0x515,0xcd,0x37,0x147]),
(13,#[0x1,0x15fe,0x1dde,0x1f7c,0x1bde,0x1fb6,0x1ff8,0x7fe,0x1b7e,0x1ef6,0xfbe,0x1eee,0x1fea]),
(17,#[0x1ffff,0x193bd,0x1e5d3,0xded5,0x1fb0d,0x9fcb,0x79bb,0x1dc3b,0x1aaf3,0x13d57,0x170ef,0x17679,0x14fe5,0xc37f,0xaded,0x12e9f,0xf727]),
(19,#[0x7ffff,0x4e5a8,0x34ec2,0x18ab6,0x4f20e,0x5f144,0x46d1c,0x5bc0c,0x60af4,0xd5cc,0x33ab0,0x2f506,0x303da,0x38b62,0x228fa,0x704f2,0x6d518,0x4372c,0x15a72]),
(23,#[0x7fffff,0x15d45a,0x1233e6,0x4c738c,0x75c1e,0x30c9f2,0x25e07a,0x38a8e6,0x502b76,0x392b52,0x4b55a4,0x37ec10,0x837ec,0x25aad2,0x4ad49c,0x6ed40a,0x67151c,0x5e07a4,0x4f930c,0x783ae0,0x31ce32,0x67cc48,0x5a2ba8]),
(29,#[0x1,0x4fedaef,0x11c6fef7,0x1a75abfd,0x1d5ed5b7,0x1e87f56f,0xe65fddb,0x53f6fed,0x1b99cfb7,0xfaf9775,0x1fb314ff,0x177b3f71,0x17f1f1cf,0x1e3cbf97,0x14dd7ef9,0x7dfaecb,0x1a7f4f1f,0x1ce3e3fb,0x3bf37bb,0x1fca337f,0xbba7d7d,0x1b7ce677,0xdfdbf29,0x16efe99d,0x1dabf85f,0x1b6adeaf,0xff56b97,0x1bdfd8e3,0x1dd6dfc9]),
(31,#[0x7fffffff,0x14b967d,0x411635db,0x4c16d671,0x2513536d,0x6a9ee405,0x71b41729,0x54687b13,0x1927165b,0x789dd821,0x7c9882b9,0x3e32557,0x2b178e61,0x456103df,0x37652985,0x769869c1,0x396196f,0x2194a6ed,0x7bc086a3,0x671e8d5,0x6aa4c7c1,0x1d41193f,0x41bb91f,0x5a68e499,0x48de162b,0x14e82d8f,0x20277957,0x36cac8a5,0xe6b6833,0x5bac6883,0x3e69d281])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10193 basis (-937) (-874)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10193 basis (-873) (-810)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10193 basis (-809) (-746)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10193 basis (-745) (-682)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10193 basis (-681) (-618)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10193 basis (-617) (-554)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10193 basis (-553) (-490)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10193 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10193 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10193 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10193 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10193 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10193 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10193 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10193 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10193 basis 23 86=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10193 basis 87 150=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10193 basis 151 214=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10193 basis 215 278=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10193 basis 279 342=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10193 basis 343 406=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10193 basis 407 470=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10193 basis 471 534=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10193 basis 535 598=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10193 basis 599 662=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10193 basis 663 726=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10193 basis 727 790=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10193 basis 791 854=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z28 : zone data 10193 basis 855 918=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z29 : zone data 10193 basis 919 943=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10193x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10193 1029089 928062387862=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-937)) (u:=943) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-874)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-810)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-746)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-682)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-618)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-554)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-490)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-426)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-362)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-298)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-234)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-170)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-106)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-42)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤22
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤86
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤150
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤214
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤278
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤342
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤406
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤470
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤534
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤598
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤662
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤726
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤790
  · exact zone_clear z26 (by omega) h26
  by_cases h27 : n≤854
  · exact zone_clear z27 (by omega) h27
  by_cases h28 : n≤918
  · exact zone_clear z28 (by omega) h28
  exact zone_clear z29 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
