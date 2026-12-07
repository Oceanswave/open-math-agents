import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2201343,974710,680619,434602,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x7ff,0x525,0x631,0x155,0x781,0x4c9,0x133,0x1f,0x2a9,0xc7,0x24b]),
(13,#[0x1fff,0x805,0x211,0xc1,0x121,0x409,0x1003,0x1003,0x409,0x121,0xc1,0x211,0x805]),
(17,#[0x1ffff,0x17f61,0x19eab,0x1e5a7,0xe4ef,0x17b55,0x1ee1d,0x13767,0x7e5d,0xe9f9,0x19bb3,0xe1df,0xab7b,0x1dc9d,0x1969f,0x155e7,0x1bfb]),
(19,#[0x7ffff,0xf698,0x44be2,0x21b96,0x7560c,0x5b18a,0x5c13c,0xaf4c,0x6a272,0x2716c,0x368e4,0x4e456,0x32f50,0x3c83a,0x518da,0x306ae,0x69d84,0x47d22,0x196f0]),
(23,#[0x1,0x78cc59,0x7a91e1,0x5e5e81,0x2bdc83,0x14a3db,0x76e823,0x2d2367,0x58caa7,0x386db1,0x771cd,0x353457,0x6a2cad,0x338ee1,0xdb61d,0x65531b,0x66c4b5,0x44176f,0x5bc529,0x413bd5,0x17a7b,0x7895f,0x1a331f]),
(29,#[0x1fffffff,0x77cfa3b,0x15ecafc7,0x1a13f7bd,0xcdff297,0x697f3bd,0x1f354d7b,0x15ae0ff7,0x1786cbbf,0xdebb6c7,0x15a74dfb,0x1f13de79,0x1af93dcd,0x1be8bdc7,0x8df77b5,0xb7bbec5,0x18ef45f7,0xcef27d7,0x79ef23f,0x17ecb96b,0x18db75ed,0x1f74d87b,0x1bfc1d6b,0x17acab3f,0xf73fa59,0x1a53fecd,0xf7bf217,0x18fd4deb,0x1717cfb9]),
(31,#[0x1,0x67a59532,0x693b8d26,0x5383f4aa,0x68d30e9e,0x3e7c3262,0x771ac44e,0x1bda31d4,0x28d4e35e,0x5072efa8,0xfac3ea4,0xd337fa0,0x7a3a12dc,0x1276aa6e,0x78bf398,0x2ecda13a,0x5c85b374,0x19cfd1e0,0x76556e48,0x3b485c5e,0x5feccb0,0x257c35f0,0x15f74e0a,0x7ac72b14,0x2b8c5bd8,0x722358ee,0x464c3e7c,0x7970cb16,0x552fc1ca,0x64b1dc96,0x4ca9a5e6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12433 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12433 basis (-672) (-609)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12433 basis (-608) (-545)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12433 basis (-544) (-481)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12433 basis (-480) (-417)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12433 basis (-416) (-353)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12433 basis (-352) (-289)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12433 basis (-288) (-225)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12433 basis (-224) (-161)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12433 basis (-160) (-97)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12433 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12433 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12433 basis 32 95=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12433 basis 96 159=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12433 basis 160 223=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12433 basis 224 287=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12433 basis 288 351=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 12433 basis 352 415=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 12433 basis 416 469=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12433x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12433 1386321 1252311763975=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-672)) (u:=469) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-609)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-545)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-481)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-417)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-353)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-289)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-225)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-161)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-97)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-33)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤31
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤95
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤159
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤223
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤287
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤351
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤415
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
