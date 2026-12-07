import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2186978,483151,674548,111767,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x1,0x4d,0x71,0x55,0x2b,0xf,0x33]),
(11,#[0x7ff,0x6e,0x456,0x2d8,0x316,0x538,0x1ca,0x68c,0x1b4,0x6a2,0x760]),
(13,#[0x1,0x1f57,0x1bbd,0x1cfb,0xf7b,0xdfb,0x1fc7,0x18ff,0x17ed,0x17bd,0x17cf,0xf77,0x1abf]),
(17,#[0x1ffff,0x14fcb,0x1d86f,0x1679b,0xbcf5,0x1b877,0x1cb4f,0xb7b5,0x77b9,0x77b9,0xb7b5,0x1cb4f,0x1b877,0xbcf5,0x1679b,0x1d86f,0x14fcb]),
(19,#[0x7ffff,0x52cd2,0x2718e,0x55c0e,0x1c2f4,0x35932,0x2227e,0x2ba92,0x47f10,0x34e58,0x1a72c,0x8fe2,0x495d4,0x7e444,0x4c9ac,0x2f438,0x703aa,0x718e4,0x4b34a]),
(23,#[0x7fffff,0x1a2fa4,0x57cc18,0x21ccf2,0x722be0,0x4b171c,0x5857a4,0x46551e,0x6f5c08,0x6e948c,0x358b52,0x4c23ec,0x37c432,0x4ad1ac,0x312976,0x103af6,0x78aa62,0x25ea1a,0x38e8d2,0x7d44e,0x4f3384,0x1833ea,0x25f458]),
(29,#[0x1fffffff,0x1e4f7375,0x1fa597b9,0x1fdeb5c1,0xbbf65cb,0xbd95f8f,0xfbbdaa3,0x1e42ef7b,0x163b7aed,0x17f74d87,0x137fca5d,0xf45f7c7,0x13ee6e2f,0x79f89ef,0x1ef59567,0x19aa6bdf,0x1de47e79,0x1d1d9df3,0x18fbe8bd,0xe94ffb3,0x186cbbfb,0xdd7b71b,0x17bdd09f,0x1156f77d,0x1c7ea6f5,0x14e9bf75,0xeb5eff,0x77a697f,0xbb3bc9f]),
(31,#[0x1,0x4876bc96,0x65d06b3c,0x70b8517e,0x3c67a750,0x359a3cb8,0x3b019fd4,0x75c5d18c,0x4eb5392a,0x37449aea,0xf72c7c8,0x125efd0a,0x4bdf5112,0x262e76d2,0x7b23e072,0x667197a4,0x25e98e66,0x4e07c4de,0x4b6e7464,0x488afbd2,0x50bf7a48,0x13e34ef0,0x575922ec,0x549cad72,0x318ba3ae,0x2bf980dc,0x1d3c59ac,0xae5e63c,0x7e8a1d0e,0x3cd60ba6,0x693d6e12])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-418) (-355)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-354) (-291)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-290) (-227)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-226) (-163)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-162) (-99)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-98) (-35)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis (-34) 29=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis 30 93=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis 94 157=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis 158 221=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis 222 285=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis 286 349=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis 350 413=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 414 477=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 478 541=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 542 584=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 1318789252487=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-418)) (u:=584) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-355)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-291)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-227)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-163)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-99)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-35)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤29
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤93
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤157
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤221
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤285
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤349
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤413
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤477
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤541
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
