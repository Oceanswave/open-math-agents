import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2499629,805990,560793,465890,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x7ff,0x4cc,0x25a,0x7c0,0x1c6,0x554,0x2aa,0x638,0x3e,0x5a4,0x332]),
(13,#[0x1fff,0x37f,0x157d,0x1a6f,0x1dd9,0x14f7,0x1e75,0xb9f,0x1bcb,0x6ef,0x1d97,0xfab,0x1fb1]),
(17,#[0x1ffff,0x6d95,0x14b39,0x131f1,0x18d63,0x1445f,0x1d781,0xea65,0x1b42d,0xd0b7,0x995d,0x7af,0x1e88b,0x11ac7,0x3e33,0x734b,0xa6d9]),
(19,#[0x1,0x3a7a4,0x5ec92,0xade6,0x26b8e,0x517d4,0x15c9e,0x7ec60,0x5c2dc,0x4c8ee,0x77132,0x3b43a,0x637e,0x793a8,0x2be8a,0x71d64,0x67b50,0x4937a,0x25e5c]),
(23,#[0x7fffff,0x4c711e,0x21a17e,0x193b4a,0x917dc,0x3ec42a,0x47924e,0x65cce0,0x15d352,0x56e1e,0x1aace4,0x6b5c24,0x243ad6,0x273558,0x7876a0,0x4acba8,0x733a6,0x7249e2,0x54237c,0x3be890,0x52dc98,0x7e8584,0x788e32]),
(29,#[0x1fffffff,0x4a80f4,0xd732,0x10659140,0x11150506,0xa920542,0x901b08a,0x10166248,0x819089c,0x70d01a0,0x2331824,0x458a540,0x708404e,0x6b48090,0x1c0418e0,0x1c6080e,0x2404b58,0x1c808438,0xa94688,0x9063310,0x1602c38,0xe442604,0x4919a02,0x14436024,0x10a81254,0x18282a22,0xa26982,0x133ac000,0xbc05480]),
(31,#[0x7fffffff,0x684dc1f8,0x788175e2,0x17aeda10,0x3f91d406,0x5636ab14,0x536e89a8,0x532e1a3c,0x5bba8216,0xcd17ca6,0x666d0b38,0x47b4b614,0x624b6ce8,0x68670fa8,0x234e0df8,0x39d17146,0x628e8b9c,0x1fb072c4,0x15f0e616,0x1736d246,0x286d2de2,0x1cd0b666,0x653e8b30,0x68415dda,0x3c5874ca,0x159176ca,0x28d56c6a,0x602b89fc,0x85b75e8,0x47ae811e,0x1f83b216])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12113 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12113 basis (-601) (-538)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12113 basis (-537) (-474)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12113 basis (-473) (-410)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12113 basis (-409) (-346)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12113 basis (-345) (-282)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12113 basis (-281) (-218)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12113 basis (-217) (-154)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12113 basis (-153) (-90)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12113 basis (-89) (-26)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12113 basis (-25) 38=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12113 basis 39 102=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12113 basis 103 166=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12113 basis 167 230=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12113 basis 231 294=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12113 basis 295 358=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12113 basis 359 418=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12113x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12113 1333145 63466825984=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-601)) (u:=418) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-538)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-474)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-410)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-346)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-282)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-218)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-154)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-90)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-26)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤38
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤102
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤166
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤230
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤294
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤358
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
