import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3424639,116374,423263,38768,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x12,0xc,0xc,0x12]),
(7,#[0x1,0x59,0x63,0x35,0x2d,0x47,0x1b]),
(11,#[0x7ff,0x525,0x631,0x155,0x781,0x4c9,0x133,0x1f,0x2a9,0xc7,0x24b]),
(13,#[0x1,0x681,0xa3,0x113,0x407,0xa41,0x10d,0xc21,0x95,0x1809,0x1221,0x1141,0x59]),
(17,#[0x1ffff,0x9f97,0x161bf,0x13cdd,0x1cf55,0x10efb,0xd3f9,0x1daad,0x1b93b,0x17277,0xd56f,0x7f2d,0x17dc3,0xabcf,0xecf3,0x1f61b,0x1a7e5]),
(19,#[0x7ffff,0x631c9,0x3d0e1,0x72227,0xfe21,0x1cb0d,0x6a495,0x49935,0x40eab,0x1a54b,0x52a59,0x55703,0x2c993,0x29257,0x30d39,0x47f1,0x6444f,0x70bd,0x138c7]),
(23,#[0x7fffff,0x32fa60,0x4e1caa,0x4fe430,0x70ec46,0x4963c6,0x30afa8,0x4ab354,0x7a10bc,0x5999a4,0x25d23c,0x1322fa,0x5f44c8,0x3c4ba4,0x25999a,0x3d085e,0x2acd52,0x15f50c,0x63c692,0x62370e,0xc27f2,0x553872,0x65f4c]),
(29,#[0x1,0x172eff56,0x1dfd33b6,0x1f5774fa,0xf8fef9c,0xd375fbe,0x1fb8ddec,0x1cce7dbe,0x16ff43fa,0x6fef78e,0x13dd6dfc,0x1bd5fb6a,0x1bfb7e52,0xdfff946,0x1fd3c7f4,0xbf8f2fe,0x18a7ffec,0x129fb7f6,0x15b7eaf6,0xfedaef2,0x1c7bdfd8,0x17f0bfda,0x1f6f9cce,0xdeec77e,0x1f7ebb2c,0xe7dfc7c,0x17cbbabe,0x1b732fee,0x1abfdd3a]),
(31,#[0x7fffffff,0x5d99ba10,0x67e68382,0x3c4b55a4,0x682fe82c,0x2d5568cc,0x1bb1649a,0x3949b64a,0x7cc00cfa,0x477b8870,0x1ce27272,0x30bd25e8,0x169acb46,0x51fc5606,0x4f9630c6,0x22af0f54,0x2af0f544,0x630c69f2,0x606a3f8a,0x62d35968,0x17a4bd0c,0x4e4e4738,0xe11dee2,0x5f30033e,0x526d929c,0x59268dd8,0x3316aab4,0x3417f416,0x25aad23c,0x41c167e6,0x85d99ba])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11329 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11329 basis (-106) (-43)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11329 basis (-42) 21=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11329 basis 22 85=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11329 basis 86 149=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11329 basis 150 213=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11329 basis 214 277=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11329 basis 278 341=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11329 basis 342 385=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11329x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11329 1205833 1101140135409=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-106)) (u:=385) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-43)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤21
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤85
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤149
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤213
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤277
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤341
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
