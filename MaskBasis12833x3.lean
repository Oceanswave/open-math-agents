import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1735655,546039,956311,830688,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x1,0x35,0x1b,0x63,0x47,0x59,0x2d]),
(11,#[0x1,0x527,0x635,0x15d,0x791,0x4e9,0x173,0x9f,0x3a9,0x2c7,0x64b]),
(13,#[0x1,0x289,0x63,0x303,0x1405,0x245,0x2d,0xd01,0x891,0x80b,0x1031,0x1181,0x451]),
(17,#[0x1,0x166e3,0xde0f,0xe53b,0x28ff,0x17927,0x12f4d,0xb5c7,0x5775,0xbba9,0x18eb5,0xcbd3,0x1927b,0x1fc51,0x1729d,0x1c1ed,0x11d9b]),
(19,#[0x7ffff,0x544da,0x27346,0x51e1c,0x592b4,0x1f832,0x6217a,0x23a9c,0x66d30,0x35f40,0x2fac,0xcb66,0x395c4,0x5e846,0x4c1f8,0x2d49a,0x3878a,0x62ce4,0x5b22a]),
(23,#[0x7fffff,0x1508df,0x427355,0x24574d,0x25193b,0x309fa1,0x1d3073,0x3849ad,0x492747,0xe23d3,0x5f4483,0x70ed41,0x2b70f,0x4122fb,0x4bc471,0x62e493,0x35921d,0x4e0cb9,0x5f90d,0x5c98a5,0x32ea25,0x2ace43,0x7b10a9]),
(29,#[0x1fffffff,0x127df29f,0x1d24ebdf,0x1e2b37ed,0x1ecd71d7,0x1d7b7ed,0xfb57679,0x17764eb7,0x1fa3d39d,0x1dfe86e3,0x51fdcfb,0x195fde55,0x17be3dc9,0x17a1bd77,0x18fcedb5,0xb6dcfc7,0x1baf617b,0x4ef1f7b,0xa9efea7,0x17cefe29,0x11d85fef,0xe72f17f,0x1b5c9bbb,0x79bab7d,0xdfb7ae1,0x1ae3acdf,0xdfb351f,0x1ef5c92f,0x1e53ef93]),
(31,#[0x1,0x2a769d54,0x49d93b38,0x639c7076,0x25c7a7c2,0x71ba3e82,0x3d0a97b4,0x56d3d90c,0x4c37f02e,0x3684bde8,0x2f56ca8c,0x1e46771a,0x4bb74598,0x62b9ef2,0x7369a25a,0x7e7005ae,0x75a00e7e,0x5a4596ce,0x4f79d460,0x19a2edd2,0x58ee6278,0x31536af4,0x17bd216c,0x740fec32,0x309bcb6a,0x2de950bc,0x417c5d8e,0x43e5e3a4,0x6e0e39c6,0x1cdc9b92,0x2ab96e54])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-342) (-279)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-278) (-215)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-214) (-151)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-150) (-87)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-86) (-23)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-22) 41=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis 42 105=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis 106 169=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis 170 233=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 234 297=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 298 361=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 362 425=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 426 489=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 490 553=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12833 basis 554 599=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 594255217615=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-342)) (u:=599) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-279)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-215)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-151)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-87)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-23)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤41
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤105
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤169
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤233
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤297
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤361
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤425
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤489
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤553
  · exact zone_clear z13 (by omega) h13
  exact zone_clear z14 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
