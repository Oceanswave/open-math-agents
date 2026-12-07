import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6463003,1273415,387219,24512,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x7f,0x64,0x38,0x52,0x4a,0x1c,0x26]),
(11,#[0x7ff,0x64c,0x2d2,0x3e0,0x18e,0x552,0x4aa,0x718,0x7c,0x4b4,0x326]),
(13,#[0x1fff,0xebb,0x7e7,0x139f,0x14bf,0x1aed,0x97f,0x1fa5,0xdd7,0x1f4b,0x1e73,0x19f9,0x175d]),
(17,#[0x1,0x1d4ae,0xecdc,0xeb5c,0x7b78,0x197a6,0x13b72,0x1e49e,0x11fe2,0x11fe2,0x1e49e,0x13b72,0x197a6,0x7b78,0xeb5c,0xecdc,0x1d4ae]),
(19,#[0x1,0x45f52,0x7132e,0x75938,0x7a474,0x278ae,0x3a768,0x433da,0x2bd92,0x3f630,0xc6fc,0x49bd4,0x5bcc2,0x16e5c,0x751e4,0x2e25e,0x1c9ae,0x74c8e,0x4afa2]),
(23,#[0x1,0x6a2db1,0x79cd09,0x339ca3,0x7b82e1,0x1f321d,0x5a4e87,0x45173b,0x2ede81,0x62e4ad,0x6ab5b,0x2c136f,0x76c835,0x5ad561,0x352747,0x17b75,0x5ce8a3,0x61725b,0x384cf9,0x741df,0x4539cd,0x10b39f,0xdb457]),
(29,#[0x1,0x156dfabd,0x1dcce7db,0x1e39f7f1,0x1e9fd3c7,0x7d7d5dd,0x1fb57f0b,0x16fe4f75,0x1ba75abf,0x1dbfb4a7,0x11bbd9fb,0x1f5d967d,0x1fff28cd,0xfe99db7,0x18f7bfb1,0x37f7bc7,0x1b6e65fd,0xcc53fff,0xf9a6ebf,0x17e6f763,0x194b7f6f,0x1f56b977,0xbbc9fdb,0x143fab7f,0xeeafaf9,0x18f2fe5f,0x3fbe71f,0x16f9ccef,0xf57edab]),
(31,#[0x1,0x31ce383b,0xf42a5ed,0x6d097bd,0x44bb7459,0x3bf3802d,0x413de751,0x7462a6d5,0x35309bcb,0x6921f2f1,0x4a8aae5b,0x33893b27,0x74171ba3,0x40ba61bf,0x6e347919,0x225ae6d3,0x4b675a45,0x189e2c77,0x7d865d03,0x45d8e82f,0x64dc91cd,0x5a755153,0xf4f8497,0x53d90cad,0x2b65462f,0xae7bc83,0x3401cfdd,0x1a2edd23,0x3de90b61,0x37a542f1,0x5c1c738d])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13633 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13633 basis (-666) (-603)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13633 basis (-602) (-539)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13633 basis (-538) (-475)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13633 basis (-474) (-411)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13633 basis (-410) (-347)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13633 basis (-346) (-283)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13633 basis (-282) (-219)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13633 basis (-218) (-155)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13633 basis (-154) (-91)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13633 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13633 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13633 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13633 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13633 basis 166 202=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13633x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13633 1591795 1471475473141=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-666)) (u:=202) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-603)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-539)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-475)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-411)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-347)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-283)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-219)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-155)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-91)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-27)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤37
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤101
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤165
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
