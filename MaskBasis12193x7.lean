import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6730041,862270,267367,15463,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0xe,0x54,0x4c,0x32,0x2a,0x70]),
(11,#[0x1,0x563,0x627,0x19d,0x695,0x1e9,0x179,0x297,0x399,0x647,0x46b]),
(13,#[0x1,0x1fea,0x1eee,0xfbe,0x1ef6,0x1b7e,0x7fe,0x1ff8,0x1fb6,0x1bde,0x1f7c,0x1dde,0x15fe]),
(17,#[0x1ffff,0x1da16,0xa9b6,0x15d4c,0x16734,0x1ebc,0x198f8,0x17e88,0x18f1a,0x163c6,0x45fa,0x7c66,0xf5e0,0xb39a,0xcaea,0x1b654,0x1a16e]),
(19,#[0x7ffff,0x5a934,0x32d98,0x1d4e2,0x1e1ca,0x64556,0x7e26,0x7d602,0x17ac4,0x68c9c,0x39316,0x235e8,0x406be,0x647e0,0x6aa26,0x53878,0x472b8,0x19b4c,0x2c95a]),
(23,#[0x7fffff,0xdfb04,0x45a2ba,0x492d56,0x2467cc,0x6a4e4a,0x71931c,0x56ed40,0x1d7078,0x151cce,0x7c9864,0x4bc0f4,0x2f03d2,0x26193e,0x7338a8,0x1e0eb8,0x2b76a,0x38c98e,0x527256,0x33e624,0x6ab492,0x5d45a2,0x20dfb0]),
(29,#[0x1,0x52a1215,0x18c2331,0x185050e1,0x40f0781,0x8154515,0x1b00dc01,0x1482412d,0x9542a9,0x4a4a185,0x12110999,0x1241b049,0x1b780003,0x4cc9803,0x18830471,0x3883047,0x10064cc9,0x100007b7,0x4836093,0x6642213,0x8614949,0x550aa41,0xd20904b,0xec037,0xa28aa05,0x783c09,0x1c28287,0x3310c61,0xa121529]),
(31,#[0x7fffffff,0x13cd17e,0x51031ff4,0x2584de6a,0x2357551a,0x7a10b7a4,0x59769464,0x12e17ab4,0x191b236e,0x4a85ceac,0x6f9d4610,0x45c17d1c,0x63923e38,0x4e233b0e,0x174ced12,0x7b68e160,0x68716de,0x48b732e8,0x70dcc472,0x1c7c49c6,0x38be83a2,0x862b9f6,0x3573a152,0x76c4d898,0x2d5e8748,0x26296e9a,0x25ed085e,0x58aaeac4,0x567b21a4,0x2ff8c08a,0x7e8b3c80])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-630) (-567)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-566) (-503)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-502) (-439)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-438) (-375)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis (-374) (-311)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis (-310) (-247)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis (-246) (-183)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis (-182) (-119)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis (-118) (-55)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12193 basis (-54) 9=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12193 basis 10 73=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12193 basis 74 137=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12193 basis 138 195=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x7 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 693883092234=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-630)) (u:=195) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-567)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-503)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-439)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-375)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-311)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-247)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-183)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-119)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-55)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤9
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤73
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤137
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
