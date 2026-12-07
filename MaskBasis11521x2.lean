import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨26167249,1155295,56704,39327,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x8,0x2,0x10,0x4]),
(7,#[0x7f,0x29,0x49,0x7,0x61,0x13,0x15]),
(11,#[0x1,0x7a4,0x6b8,0x574,0x7c8,0x4ce,0x732,0x13e,0x2ea,0x1d6,0x25e]),
(13,#[0x1,0x1e3f,0xff5,0x16df,0x17bb,0x1ded,0x19f7,0x1be7,0xdef,0x177b,0x1edb,0xbfd,0x1f1f]),
(17,#[0x1,0x1eb6b,0x1be67,0x1cfab,0xb6bf,0xf9f5,0x1ec6f,0x37fb,0x67df,0x1ef99,0x17fb1,0x1d8df,0xbe7d,0x1f5b5,0x157cf,0x199f7,0x15b5f]),
(19,#[0x7ffff,0x718e4,0x2f438,0x7e444,0x8fe2,0x34e58,0x2ba92,0x35932,0x55c0e,0x52cd2,0x4b34a,0x703aa,0x4c9ac,0x495d4,0x1a72c,0x47f10,0x2227e,0x1c2f4,0x2718e]),
(23,#[0x7fffff,0x35a7a,0x441f66,0xcb63c,0x753416,0x51caa6,0x14a5da,0x3a91f0,0x3a231e,0x41bbd0,0x6646b4,0x338ec8,0x1371cc,0x2d6266,0xbdd82,0x78c45c,0xf895c,0x5ba528,0x65538a,0x682cae,0x3c6d30,0x66f822,0x5e5ac0]),
(29,#[0x1,0x1bdfd8e3,0x1b6adeaf,0x16efe99d,0x1b7ce677,0x1fca337f,0x1ce3e3fb,0x7dfaecb,0x1e3cbf97,0x177b3f71,0xfaf9775,0x53f6fed,0x1e87f56f,0x1a75abfd,0x4fedaef,0x1dd6dfc9,0xff56b97,0x1dabf85f,0xdfdbf29,0xbba7d7d,0x3bf37bb,0x1a7f4f1f,0x14dd7ef9,0x17f1f1cf,0x1fb314ff,0x1b99cfb7,0xe65fddb,0x1d5ed5b7,0x11c6fef7]),
(31,#[0x1,0x733155b2,0x3b1b4f06,0x7362bc2a,0x1adf029e,0x2e3d13b2,0x6f5a2c4c,0x13df25b0,0x28ce3fe,0x5250e73e,0x9ad4fa6,0x6d33eb08,0x2cfa32d8,0x2ae4b86e,0x61be7aa,0x2fabb02a,0x540dd5f4,0x55e7d860,0x761d2754,0x1b4c5f34,0x10d7ccb6,0x65f2b590,0x7ce70a4a,0x7fc73140,0xda4fbc8,0x32345af6,0x4dc8bc74,0x7940fb58,0x543d46ce,0x60f2d8dc,0x4daa8cce])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-1001) (-938)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-937) (-874)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-873) (-810)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-809) (-746)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-745) (-682)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-681) (-618)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis (-617) (-554)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis (-553) (-490)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11521 basis 23 49=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 763774963319=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1001)) (u:=49) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-938)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-874)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-810)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-746)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-682)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-618)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-554)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-490)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-426)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-362)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-298)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-234)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-170)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-106)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-42)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤22
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
