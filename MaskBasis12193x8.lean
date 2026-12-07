import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1887032,267367,862270,694151,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x1,0x6b8,0x7c8,0x732,0x2ea,0x25e,0x7a4,0x574,0x4ce,0x13e,0x1d6]),
(13,#[0x1,0x1fab,0xeef,0xf9f,0x16f7,0x1b6f,0x3ff,0x1ff1,0x1db7,0x1bdb,0x1e7d,0x1ddd,0x157f]),
(17,#[0x1ffff,0x1bb42,0x1b2a6,0x14cae,0xe696,0x7af0,0xcc7c,0x117e8,0x6b1e,0x1e358,0x5fa2,0xf8cc,0x3d78,0x1a59c,0x1d4ca,0x19536,0x10b76]),
(19,#[0x7ffff,0x5a592,0x36986,0x11cae,0x1e29c,0x55136,0x647e,0x6be80,0x46bd0,0x2ce4c,0x32734,0xbd62,0x17d6,0x7e260,0x6c8aa,0x39478,0x75388,0x6196c,0x49a5a]),
(23,#[0x7fffff,0x3041bf,0xb4575,0x2ad24b,0x119f31,0x12b527,0xc98e7,0x2056ed,0x570783,0x4e2a39,0x130c9f,0x692f03,0x40f497,0x7930c9,0x1c5473,0x41e0eb,0x376a05,0x671931,0x64ad49,0xcf989,0x524b55,0x2ea2d1,0x7d820d]),
(29,#[0x1,0xa54242a,0x6308cc4,0x282870e,0xf07812,0x2a8a2a8,0x370076,0x12096d2,0x1542a904,0x9430a4a,0x4266642,0xd824c90,0x3dbc,0x130064cc,0x11c7106,0x18238e20,0xcc98032,0xf6f0000,0x24c906c,0x10999908,0x149430a4,0x82550aa,0x12da4120,0x1b803b00,0x5514550,0x120783c0,0x1c385050,0x8cc4318,0x15090a94]),
(31,#[0x7fffffff,0xfd1679,0x114bfe3,0x6c8692b3,0x45575625,0x725ed085,0x69a4c52d,0x50e90b57,0x3136263b,0x1ab9d0a9,0x7b0862b9,0x3a2717d,0x78938c71,0x437311cb,0x2245b997,0x36f06871,0xe160f6d,0x699da245,0x5388cec3,0xe31c91f,0x3e8e45c1,0x1d4610df,0x150b9d59,0x5c646c8d,0x6ad0970b,0x34a32597,0x210b7a4f,0x246aeaa3,0x4d496137,0x47fd2881,0x1e68bf01])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-195) (-132)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-131) (-68)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-67) (-4)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-3) 60=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis 61 124=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis 125 188=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis 189 252=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis 253 316=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis 317 380=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12193 basis 381 444=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12193 basis 445 508=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12193 basis 509 572=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12193 basis 573 630=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x8 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 253321404803=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-195)) (u:=630) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-132)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-68)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-4)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤60
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤124
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤188
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤252
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤316
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤380
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤444
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤508
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤572
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
