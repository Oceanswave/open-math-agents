import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6262573,479396,396825,213959,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x7ff,0x1c6,0x3e,0x4cc,0x554,0x5a4,0x25a,0x2aa,0x332,0x7c0,0x638]),
(13,#[0x1fff,0x1dba,0xfce,0x1f9c,0x12fe,0x1bae,0xbfa,0x17f4,0x1d76,0x1fd2,0xe7e,0x1cfc,0x176e]),
(17,#[0x1ffff,0x5d3f,0x10dfd,0x1b3cd,0x1d579,0x1877d,0x1f2d3,0x16ab7,0x1bdc9,0x4ef7,0x1b55b,0x12d3f,0xfb87,0x7aaf,0xcf37,0xfec3,0x1f2e9]),
(19,#[0x1,0x5c64d,0x63a53,0x50fd1,0x691ad,0x4fc91,0x7710b,0x2745d,0x3cc71,0x55d25,0x24bab,0xe33d,0x3a2e5,0x508ef,0x93f3,0x35897,0xbf0b,0x4a5c7,0x3263b]),
(23,#[0x7fffff,0x346b25,0x4f2439,0xbc553,0x30af49,0x6a2707,0x119ba5,0x425f45,0x5f10c9,0x4c18af,0x3d881d,0x4962e3,0x474693,0x3811bd,0x751833,0x1308fb,0x22fa43,0x25d989,0x60e457,0x12f50d,0x4aa3d1,0x1c24f3,0x24d62d]),
(29,#[0x1fffffff,0x14d87bfb,0x1dc7df45,0x1d34bf9d,0x1bdf90bb,0x1791f9e7,0xfdd69d3,0x1d7b2bf1,0xb2acfef,0xfb156f7,0x1deb5c1f,0xe2f9f73,0x16ebdb8d,0x1b9baf93,0xecdff29,0x53fecdd,0x127d7677,0xc76f5db,0x13be7d1d,0x1e0eb5ef,0x1bdaa37d,0x1dfcd535,0x3f537af,0x12e5aefd,0x19e7e27b,0x17427ef7,0xe7f4b2f,0x8bef8ef,0x17f786cb]),
(31,#[0x7fffffff,0x2da8318f,0xda3c8d5,0x72907eb,0x50e2d91b,0x28609e7d,0x3f5cc7,0x2ae662c9,0x7341a94d,0x4d27a60b,0x49d43d51,0x4cdcba5,0x11505abf,0x76106d27,0x1c8cf869,0x4a0cd277,0x6e4b3053,0x161f3139,0x64b6086f,0x7d5a0a89,0x25d3b321,0xabc2b93,0x5065e4b3,0x329582cf,0x13466755,0x633afc01,0x3e790615,0x589b470b,0x57e094e1,0x2b13c5b1,0x718c15b5])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13729 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13729 basis (-245) (-182)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13729 basis (-181) (-118)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13729 basis (-117) (-54)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13729 basis (-53) 10=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13729 basis 11 74=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13729 basis 75 138=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13729 basis 139 202=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13729 basis 203 203=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13729x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13729 1608638 1652017331356=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-245)) (u:=203) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-182)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-118)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-54)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤10
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤74
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤138
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤202
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
