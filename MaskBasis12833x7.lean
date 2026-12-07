import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨19608472,1094505,103091,84017,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x1,0x36,0x1e,0x6a,0x56,0x78,0x6c]),
(11,#[0x7ff,0x6e0,0x68a,0x5b0,0x2cc,0x14e,0x728,0x334,0xda,0x516,0x76]),
(13,#[0x1,0x628,0x4e0,0x216,0x1482,0x1844,0x134,0xb20,0x886,0x104a,0x1a10,0x1c8,0x518]),
(17,#[0x1ffff,0xe696,0x6b1e,0x3d78,0x10b76,0x14cae,0x117e8,0xf8cc,0x19536,0x1b2a6,0xcc7c,0x5fa2,0x1d4ca,0x1bb42,0x7af0,0x1e358,0x1a59c]),
(19,#[0x1,0x4d71c,0x70b72,0x31bf0,0x7b50c,0x4f48e,0x5f528,0x4774c,0x3a8f2,0x6f524,0x24af6,0x4f15c,0x32ee2,0x14afa,0x712f2,0x30ade,0xfd8c,0x4ed0e,0x38eb2]),
(23,#[0x7fffff,0x49d1e4,0x21d6b2,0x7ca846,0x1c47a6,0x65cce,0x6ab09c,0x1df448,0x17e434,0x574d48,0x507876,0x5b9314,0x28c9da,0x6e1e0a,0x12b2ea,0x2c27e8,0x122fb8,0x390d56,0x733a60,0x65e238,0x62153e,0x4d6b84,0x278b92]),
(29,#[0x1,0xd72eff5,0x16ddfd33,0x9f5f577,0x1df38f8f,0xebf7cd3,0x171bbd9f,0x199cfb7d,0xadfe87f,0x38dfdef,0x17f27bad,0x1edab7ab,0xdf94b7f,0x1ffe519b,0x1f4f1fd3,0x12fe3cbf,0x16629fff,0x1fb4a7ed,0x157b56df,0xd7793fb,0x1defec71,0x1f85fed5,0xfb7ce67,0x1e6f763b,0x12cfbf5d,0x1c7c73ef,0x1babebe5,0x132feedb,0xbfdd3ad]),
(31,#[0x7fffffff,0x2167199b,0x943696f,0x3b2163f,0x14c3345f,0x39b69231,0x11e8f5d,0x56eea085,0x730b15f,0x6810b6eb,0x4b868f29,0x1621fb07,0x405713f9,0x226a29b7,0x6628e8b9,0x2ad8d4a3,0x452b1b55,0x1d171467,0x6d945645,0x1fc8ea03,0x60df8469,0x14f161d3,0x576d0817,0x7a8d0ce1,0x2105776b,0x3af17881,0xc496d9d,0x7a2cc329,0x7c684dc1,0x7696c291,0x5998e685])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-686) (-623)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-622) (-559)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-558) (-495)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-494) (-431)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-430) (-367)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-366) (-303)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis (-302) (-239)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis (-238) (-175)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis (-174) (-111)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis (-110) (-47)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis (-46) 17=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 18 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x7 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 87865016957=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-686)) (u:=64) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-623)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-559)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-495)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-431)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-367)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-303)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-239)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-175)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-111)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-47)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤17
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
