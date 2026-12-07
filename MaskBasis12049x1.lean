import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1885064,127803,884996,633635,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x7f,0x64,0x38,0x52,0x4a,0x1c,0x26]),
(11,#[0x7ff,0x583,0x22d,0x50d,0x4d1,0xe5,0x271,0xb3,0x30b,0x345,0x41b]),
(13,#[0x1,0xa24,0x630,0xc6,0x5a0,0x1448,0x1016,0x1a02,0x48a,0x168,0x18c0,0x318,0x914]),
(17,#[0x1ffff,0x78d6,0x5bb4,0x1117e,0x14db2,0x663e,0x195d4,0x1ebc0,0x1cd2c,0xd2ce,0xf5e,0xaea6,0x1f198,0x136ca,0x1fa22,0xb768,0x1ac78]),
(19,#[0x1,0x47d86,0x342be,0x3487e,0x4e754,0x3752c,0xb75c,0x4f98a,0x71b92,0x4f658,0x1a6f2,0x49d8e,0x519f2,0x3aed0,0x34aec,0x2ae72,0x7e12c,0x7d42c,0x61be2]),
(23,#[0x1,0x44dbe1,0x6574a3,0x7ca513,0x38662f,0x6652c7,0x3ba18d,0xbbd49,0x1e847d,0x53598b,0x2c7837,0x1b53d1,0xbcad9,0x6c1e35,0x519acb,0x3e2179,0x12bdd1,0x3185dd,0x634a67,0x74661d,0x48a53f,0x452ea7,0x7db23]),
(29,#[0x1,0x1efa79e5,0x1fe3fe31,0x15f6adf5,0x1ffea52b,0x1f8c7fc7,0xcdbfdb3,0xd5beb5f,0xebbaee7,0x775dd77,0x1fff5295,0x1e6f67e3,0x17d3cf2f,0x1f1f9bd9,0x16cd9b7f,0x1fb66cdb,0x6f67e3f,0x1d3cf2fb,0x11f9bd9f,0xa52bfff,0x1baeebb9,0x19dd775d,0x1eb5f6ad,0x136ff6cd,0x18ff8c7f,0x15295fff,0xbed5beb,0x31ff1ff,0x9e797df]),
(31,#[0x7fffffff,0x5159176c,0x231736d2,0x7d468670,0xd1e532e,0x6e0fc684,0x6ab63528,0x43696f12,0x11a706fc,0x5addd410,0x78bc40ba,0x27f3015c,0x2d998e68,0x45c519ce,0x345f2986,0x5ebb6840,0x216dd7a,0x6194fa2c,0x7398a3a2,0x167199b4,0x3a80cfe4,0x5d023d1e,0x82bbb5a,0x3f60e588,0x48f696c2,0x14ac6d56,0x2163f076,0x74ca78b0,0xe6162be,0x4b6ce8c4,0x36e89a8a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12049 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12049 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12049 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12049 basis 32 95=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12049 basis 96 159=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12049 basis 160 223=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12049 basis 224 287=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12049 basis 288 351=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12049 basis 352 415=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12049 basis 416 479=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12049 basis 480 543=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12049 basis 544 607=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12049 basis 608 670=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12049x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 12049 1322593 1209685159190=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-96)) (u:=670) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-33)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤31
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤95
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤159
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤223
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤287
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤351
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤415
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤479
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤543
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤607
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
