import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2046590,502247,912046,491451,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x1,0x63,0x2d,0x1b,0x59,0x35,0x47]),
(11,#[0x1,0x54b,0x267,0x38d,0x497,0x1f1,0xf9,0x693,0x31d,0x665,0x52b]),
(13,#[0x1fff,0x20c,0x70,0x242,0x1500,0x444,0x1024,0x902,0x888,0x2a,0x1090,0x380,0xc10]),
(17,#[0x1ffff,0x16ed0,0xdb2a,0x17532,0x12ce6,0x1781e,0x18f8c,0xbf44,0xd63c,0xf1ac,0x8bf4,0xc7c6,0x1e07a,0x19cd2,0x132ba,0x1536c,0x2dda]),
(19,#[0x7ffff,0x12b4b,0x530cd,0x4472b,0x270f1,0x289b5,0x70647,0x680d7,0xd7a1,0x18b39,0x1cd19,0x5eb1,0x6b017,0x6260f,0x2d915,0xf0e5,0x54e23,0x330cb,0x52d49]),
(23,#[0x1,0x36a995,0x4b6999,0x635563,0x61cb69,0x3b3741,0x391e27,0x406f3d,0x6d16e1,0x1ea0af,0x1f9a0b,0x68617b,0x5e8617,0x5059f9,0x750579,0x768b7,0x3cf603,0x64789d,0x2ecdd,0x16d387,0x46aac7,0x1996d3,0x29956d]),
(29,#[0x1fffffff,0xbd56fb5,0x167fcd99,0xbaafd57,0x18f1ebeb,0x16f93ed9,0x177b3337,0x1b99de73,0x1e47fc4f,0x11c77cfb,0xdf6fb49,0xdead6af,0xdadaf3d,0x1fc243ff,0x1b7e1f0f,0x1c3e1fb7,0x1ff090ff,0xf3d6d6d,0x1d5ad5ed,0x4b7dbed,0x17cfb8e3,0x1c8ff89f,0x139ee677,0x1b3337bb,0x6df27db,0x15f5e3c7,0x1aafd575,0x66cff9b,0xb7daaf5]),
(31,#[0x1,0x487c69e6,0x34c17eb4,0x35ac895e,0x1f74e512,0x57021fbc,0x4a6399f4,0x6385cabc,0x56bb2b24,0x7c556ce,0x237f4558,0x57dcd818,0x61c97d1a,0x6e0f7c88,0x784ec572,0x5971b664,0x266d8e9a,0x4ea3721e,0x113ef076,0x58be9386,0x181b3bea,0x1aa2fec4,0x736aa3e0,0x24d4dd6a,0x3d53a1c6,0x2f99c652,0x3df840ea,0x48a72ef8,0x7a9135ac,0x2d7e832c,0x67963e12])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-315) (-252)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-251) (-188)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-187) (-124)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis 5 68=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis 69 132=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis 133 196=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis 197 260=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 261 324=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 325 388=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 389 452=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 453 516=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 517 572=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 541268546052=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-315)) (u:=572) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-252)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-188)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-124)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-60)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤4
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤68
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤132
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤196
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤260
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤324
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤388
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤452
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤516
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
