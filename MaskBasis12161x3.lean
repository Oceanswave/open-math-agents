import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨15449873,634215,113152,79319,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x35,0x1b,0x63,0x47,0x59,0x2d]),
(11,#[0x7ff,0x22d,0x4d1,0x271,0x30b,0x41b,0x583,0x50d,0xe5,0xb3,0x345]),
(13,#[0x1,0x606,0xb4,0x5a,0x512,0xc60,0x1144,0x8a2,0x18c,0x1228,0x1680,0xb40,0x1818]),
(17,#[0x1,0xdafd,0x7df3,0x19f57,0x15fad,0xaf9f,0x1b1bf,0x1fb1b,0x1ccfb,0x17ccf,0x1637f,0x1f637,0x1e7d5,0xd7eb,0x1abe7,0x13ef9,0xfd6d]),
(19,#[0x7ffff,0x72c86,0x2e09e,0x16c4e,0xcbd4,0x35730,0x32de,0x2f8a2,0x55b18,0x44e5a,0x5a722,0x18daa,0x451f4,0x7b4c0,0xceac,0x2bd30,0x72368,0x79074,0x6134e]),
(23,#[0x7fffff,0x7e8584,0x3be890,0x7249e2,0x4acba8,0x273558,0x6b5c24,0x56e1e,0x65cce0,0x3ec42a,0x193b4a,0x4c711e,0x788e32,0x52dc98,0x54237c,0x733a6,0x7876a0,0x243ad6,0x1aace4,0x15d352,0x47924e,0x917dc,0x21a17e]),
(29,#[0x1fffffff,0x1fcd99b3,0xbebc78f,0x17bbd999,0x123fe27f,0x17da4b7d,0x19eb6b6b,0x1edf87c3,0x1c243fff,0x157b7ab5,0x18ef9f71,0x73dccef,0x1e4fb66d,0xaebaafd,0xab7daaf,0x1d56fb55,0xfd575d5,0xd9b7c9f,0x1dccef39,0x3be7dc7,0xb57b7ab,0x1fff090f,0x10f87edf,0x15b5b5e7,0xfb496fb,0x1f91ff13,0x666f77b,0x1c78f5f5,0x13666cff]),
(31,#[0x1,0xe664bd3,0x10ed792d,0x9bd381f,0x1741acf3,0x51925b73,0x5c28bf7,0x5e9488af,0x467a7507,0x248a17ef,0x3347970d,0x5e04f8d3,0x4067f51d,0x3b2bac91,0x62e8c675,0x39549cad,0x35392a9d,0x2e631747,0x935d4dd,0x38afe603,0x4b1f207b,0x30e9e2cd,0x77e85125,0x60ae5e63,0x7511297b,0x6fd143a1,0x4eda498b,0x4f3582e9,0x781cbd91,0x349eb709,0x4bd26671])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12161 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12161 basis (-467) (-404)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12161 basis (-403) (-340)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12161 basis (-339) (-276)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12161 basis (-275) (-212)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12161 basis (-211) (-148)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12161 basis (-147) (-84)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12161 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12161 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12161 basis 45 83=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12161x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12161 1341077 407295399670=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-467)) (u:=83) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-404)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-340)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-276)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-212)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-148)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-84)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-20)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤44
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
