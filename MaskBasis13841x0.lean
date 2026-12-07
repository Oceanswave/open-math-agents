import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1661405,813264,1189333,830729,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0x63,0x2d,0x1b,0x59,0x35,0x47]),
(11,#[0x1,0x52e,0x674,0x35c,0x792,0x4f8,0x1f2,0x49e,0x3ac,0x2e6,0x74a]),
(13,#[0x1,0xf7b,0x17ed,0x1abf,0x1cfb,0x18ff,0xf77,0x1bbd,0x1fc7,0x17cf,0x1f57,0xdfb,0x17bd]),
(17,#[0x1,0x1d6d7,0xf99f,0x7d5f,0x16bf5,0x13eaf,0x11bfd,0x1fd8d,0x1df33,0x133ef,0xc6ff,0xff63,0x1d5f3,0xbf5b,0x1eaf9,0x1e67d,0x1adaf]),
(19,#[0x1,0x5745c,0x233f2,0x71e52,0x5d5a4,0xfd1a,0x6b12e,0x2f31c,0x36e32,0x77d08,0x10bee,0x4c76c,0x38cf4,0x748d6,0x58bf0,0x25aba,0x4a78e,0x4fcc4,0x3a2ea]),
(23,#[0x1,0x40bd3d,0x7105db,0x51b6c3,0x3b5345,0x1ec655,0x36528f,0x61f523,0xf9a33,0x75609d,0x16b9b1,0x6e1671,0xe6877,0xd9d69,0x3906af,0x4c59f1,0x44af87,0x714a6d,0x2a6379,0x22cadd,0x436d8b,0x5ba08f,0x3cbd03]),
(29,#[0x1fffffff,0xbf1ebd9,0x166ff94b,0x9af7f35,0x1de1b2ef,0x14dfbad3,0x175f27b9,0x1bbdaa37,0xf8ef45f,0x1bc8fcf3,0xdc6dbaf,0x183ad7bf,0xcbdcfe9,0x1bf2177b,0xe6e2f9f,0x1e7d1d9d,0x17ba13f7,0x5fcef4d,0x1f7ad707,0x1d76d8ed,0x13cfc4f7,0x1e8bdc7d,0x1b156f77,0x7793ebb,0x12d77ecb,0x1dd361ef,0xb3fbd65,0x14a7fd9b,0x6f5e3f5]),
(31,#[0x1,0x799e6a60,0x3ec696a8,0x3edc8d84,0x4bbce468,0x5fe1498c,0x4af9e2b0,0x2503ae7e,0x749a9ee0,0x67e960d4,0x32ebe852,0x719d127a,0x748cef82,0x499f543c,0x4c76155e,0x116b2ed6,0x6b74d688,0x7aa86e32,0x3c2af992,0x41f7312e,0x5e48b98e,0x4a17d74c,0x2b0697e6,0x779592e,0x7e75c0a4,0xd479f52,0x319287fa,0x16273dd2,0x21b13b7c,0x1569637c,0x656799e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13841 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13841 basis (-406) (-343)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13841 basis (-342) (-279)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13841 basis (-278) (-215)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13841 basis (-214) (-151)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13841 basis (-150) (-87)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13841 basis (-86) (-23)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13841 basis (-22) 41=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13841 basis 42 105=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13841 basis 106 169=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13841 basis 170 233=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13841 basis 234 297=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13841 basis 298 361=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13841 basis 362 425=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13841 basis 426 489=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13841 basis 490 553=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13841 basis 554 594=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13841x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 13841 1628362 2016195300936=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-406)) (u:=594) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-343)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-279)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-215)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-151)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-87)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-23)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤41
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤105
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤169
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤233
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤297
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤361
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤425
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤489
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤553
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
