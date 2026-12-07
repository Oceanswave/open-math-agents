import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1795840,680619,974710,251923,-1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x7ff,0x692,0x38c,0x52a,0xf8,0x266,0x664,0x1f0,0x54a,0x31c,0x496]),
(13,#[0x1fff,0xa01,0x221,0x83,0x421,0x49,0x7,0x1801,0x481,0x109,0x1041,0x111,0x15]),
(17,#[0x1ffff,0x186fe,0xf55e,0xfe5a,0x13bdc,0x1bdaa,0x3bee,0xdd9e,0x1d3f2,0x13f2e,0x1e6ec,0x1df70,0x156f6,0xef72,0x169fc,0x1eabc,0x1fd86]),
(19,#[0x7ffff,0x65bc,0x147d2,0x9a76,0x57306,0x1b546,0x41d3c,0x5ea0c,0x722b4,0x6d1c8,0x138b6,0x2d44e,0x3057a,0x3cb82,0x62ad8,0x60cea,0x6e590,0x4be28,0x3da60]),
(23,#[0x1,0x668cc7,0x787895,0x7605e9,0x6ac13b,0x2536f1,0x3b7c41,0x96b9b,0x298de5,0x36c3a3,0x1c770b,0x54595b,0x5a9a2b,0x50ee39,0x45c36d,0x27b195,0x59d691,0x23edd,0xf6ca5,0x5c8357,0x17a06f,0x291e1f,0x633167]),
(29,#[0x1fffffff,0xdc5f3ee,0x178fd4de,0xbbdefc8,0x19ba53fe,0x12cbdcfe,0x167f7aca,0xeb5eff0,0x1b0f7f74,0x1baf6e36,0x1972d77e,0xf791f9e,0x1de4faec,0x77a2fbe,0x16f77d8a,0x146fbbda,0x1f7d17b8,0xdd7c9ee,0x1e7e27bc,0x1fbad3a6,0x1b1dbd76,0xbbfbc36,0x3fdeb5c,0x14d7bf9a,0x1fcef4d2,0x1ff29766,0x4fdef74,0x1ecafc7a,0x1df3e8ec]),
(31,#[0x1,0x532a6979,0x364b1dc9,0x1554bf07,0xb7970cb,0x4f91930f,0x47772235,0x37b0ae31,0x158a7ac7,0x69c1457d,0x61af8257,0x7d996017,0x242e2f3b,0x4aadc91d,0x4e7e8f01,0x390b66e9,0x1766d09d,0xf17e73,0x3893b553,0x5cf47425,0x680699bf,0x6a41f587,0x3ea28397,0x635e51a9,0xc750ded,0x2c44eee3,0x70c989f3,0x530e9ed1,0x60fd2aa9,0x13b8d26d,0x1e9654cb])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12433 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12433 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12433 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12433 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12433 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12433 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12433 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12433 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12433 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12433 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12433 basis 577 640=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12433 basis 641 704=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12433 basis 705 768=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12433 basis 769 832=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12433 basis 833 896=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12433 basis 897 960=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12433 basis 961 1024=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12433 basis 1025 1088=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12433 basis 1089 1141=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12433x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 12433 1386321 1713801840173=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=1) (u:=1141) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤64
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤128
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤192
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤256
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤320
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤384
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤448
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤512
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤576
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤640
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤704
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤768
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤832
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤896
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤960
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤1024
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤1088
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
