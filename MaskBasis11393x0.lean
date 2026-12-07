import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1911183,47101,759708,570593,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x19,0xb,0x15,0x7]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x1,0x3a5,0x4b9,0x475,0x749,0x48f,0x713,0x12f,0x2e3,0x1d3,0x25d]),
(13,#[0x1,0x9c,0x152,0x1340,0x110c,0x684,0x1828,0x506,0x858,0xc22,0xb2,0x12a0,0xe40]),
(17,#[0x1ffff,0xabcf,0x17277,0x10efb,0x9f97,0xecf3,0xd56f,0xd3f9,0x161bf,0x1f61b,0x7f2d,0x1daad,0x13cdd,0x1a7e5,0x17dc3,0x1b93b,0x1cf55]),
(19,#[0x1,0x1547e,0x3776,0x69e58,0x515b6,0xbc7a,0x6996a,0x3639c,0x36536,0x77b80,0x1dee,0x6ca6c,0x39c6c,0x56996,0x5e3d0,0x6da8a,0x1a796,0x6eec0,0x7e2a8]),
(23,#[0x7fffff,0x6eb580,0x39e88a,0x7329a2,0x4ac2ec,0x2f7058,0x6b4e0c,0x45ae1a,0x24dcf0,0x33c42e,0x8bb6a,0xe513e,0x7c8a70,0x56dd10,0x7423cc,0xf3b24,0x5875a2,0x3072d6,0x1a0ef4,0x374352,0x4594ce,0x51179c,0x1ad76]),
(29,#[0x1,0x1529509,0x1198863,0x1414387,0x481e0f,0x8a2a815,0x100dc01d,0xda41209,0x1548255,0x9286149,0x6422133,0x93241b,0x180003db,0x12664c01,0x38e20c1,0xc11c71,0xc9993,0x16f00007,0x16093241,0x13211099,0x4a18525,0xa904aa1,0x412096d,0xe00ec03,0xa055145,0x1c1e0481,0x1870a0a1,0x11846621,0x42a52a1]),
(31,#[0x1,0x18ceb8ba,0x47c0e5ec,0x4f8d3bc,0x743bf450,0x33d3a83c,0x5125efd0,0x746496dc,0x7f301b8a,0x2d21daf2,0x4e4aa75a,0x338cbd26,0x76575922,0x60ba679a,0x6b347970,0x2252f7d4,0x2bef4a44,0xe9e2cd6,0x59e65d06,0x449aea6e,0x64bd31cc,0x5ae55272,0x4f5b84b4,0x51d80cfe,0x3b69262e,0xbf7a48a,0x3c15cbcc,0xa2fdc2e,0x3dcb1f20,0x37a703e2,0x5d1d7318])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11393 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11393 basis (-42) 21=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11393 basis 22 85=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11393 basis 86 149=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11393 basis 150 213=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11393 basis 214 277=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11393 basis 278 341=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11393 basis 342 405=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11393 basis 406 469=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11393 basis 470 533=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11393 basis 534 597=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11393 basis 598 661=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11393 basis 662 681=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11393x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 11393 1216065 926536823020=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-42)) (u:=681) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤21
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤85
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤149
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤213
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤277
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤341
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤405
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤469
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤533
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤597
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤661
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
