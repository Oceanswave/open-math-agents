import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨8821530,857797,282427,240583,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x1,0x5d4,0x33a,0x5c6,0x5e4,0x7c4,0x23e,0x27a,0x63a,0x5cc,0x2ba]),
(13,#[0x1,0x858,0x1340,0x12a0,0x1828,0x9c,0xc22,0x110c,0xe40,0x506,0x152,0xb2,0x684]),
(17,#[0x1ffff,0x54db,0x59cd,0x331f,0x158f1,0x1a22f,0x103d7,0x1a995,0xdda1,0x16ed,0xa657,0x1af03,0x1d117,0x3c6b,0x1e331,0xce69,0x16ca9]),
(19,#[0x1,0x612cf,0x6d075,0x7234d,0x29f31,0x1cea9,0x7b0d1,0x59f5,0x58d2b,0x52763,0x46e4b,0x54b1b,0x2f9a1,0xb0df,0x15739,0xcf95,0x32c4f,0x2e0b7,0x73487]),
(23,#[0x7fffff,0x64a553,0x39318d,0x57118b,0xbc25b,0x3e20f1,0x236a47,0x492ea3,0x49be5,0x30632f,0xafd09,0x3c5833,0x4c1a3d,0x10bf51,0x74c60d,0x27d921,0x457493,0x6256c5,0xf047d,0x5a43d1,0x5188eb,0x318c9d,0x4aa527]),
(29,#[0x1,0x12f14240,0x1826b808,0xc0e2924,0xf4020e2,0x11c53202,0x6c106b0,0x3412a26,0x6a8d404,0x13d08450,0xd0e808c,0x10265704,0xb6c508,0x12111362,0x46c841c,0xe084d88,0x11b22212,0x428db40,0x83a9902,0xc405c2c,0x28842f2,0x80ac558,0x191520b0,0x35820d8,0x101328e2,0x11c100bc,0x9251c0c,0x4075906,0x90a3d2]),
(31,#[0x1,0x3fb88938,0x4aeb8fc0,0x2749f686,0x60ddf88a,0xb71bac6,0x5d3e6096,0x1ab3b658,0x7d40e2e6,0x4e236d78,0x45ce7a16,0x3d8566ac,0x36a24bbc,0x52b89f2c,0x479c9b4a,0x282e657e,0x7ea67414,0x52d939e2,0x34f91d4a,0x3dd2456c,0x3566a1bc,0x685e73a2,0x1eb6c472,0x674702be,0x1a6dcd58,0x69067cba,0x635d8ed0,0x511fbb06,0x616f92e4,0x3f1d752,0x1c911dfc])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13921 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13921 basis (-421) (-358)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13921 basis (-357) (-294)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13921 basis (-293) (-230)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13921 basis (-229) (-166)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13921 basis (-165) (-102)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13921 basis (-101) (-38)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13921 basis (-37) 26=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13921 basis 27 90=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13921 basis 91 138=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13921x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13921 1642501 2664090232482=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-421)) (u:=138) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-358)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-294)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-230)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-166)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-102)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-38)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤26
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤90
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
