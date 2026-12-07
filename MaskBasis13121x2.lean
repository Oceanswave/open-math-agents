import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2470918,1495805,833777,132855,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x7ff,0x239,0x5c1,0x233,0x22b,0x21b,0x585,0x545,0x4c5,0x3b,0x1c5]),
(13,#[0x1fff,0xdde,0x13de,0x1bf8,0x197e,0xebe,0x1f6a,0x15be,0x1f5c,0x1fa6,0x7f6,0x1ef2,0x1eec]),
(17,#[0x1ffff,0x186fe,0xf55e,0xfe5a,0x13bdc,0x1bdaa,0x3bee,0xdd9e,0x1d3f2,0x13f2e,0x1e6ec,0x1df70,0x156f6,0xef72,0x169fc,0x1eabc,0x1fd86]),
(19,#[0x7ffff,0x49c63,0x21c2f,0x7c889,0x847f,0x65869,0x2ea49,0x13593,0x1d57,0x16695,0x29669,0x6ab81,0x49ac9,0x12575,0x161a7,0x7e211,0x1113f,0x74385,0x46393]),
(23,#[0x1,0x552db4,0x736718,0x31d5c6,0x3f0b68,0x3e1f14,0x1b52b6,0x515d2e,0x4fbe40,0x6e60ce,0x5fa912,0x6cf360,0x6cf36,0x4895fa,0x730676,0x27df2,0x74ba8a,0x6d4ad8,0x28f87c,0x16d0fc,0x63ab8c,0x18e6ce,0x2db4aa]),
(29,#[0x1fffffff,0x14809035,0x9820513,0x41198c1,0x21b0125,0x13124405,0x1c0580b,0x14454141,0x210e39,0x3d0095,0x18380831,0x6758001,0x114a8045,0x4a90a81,0x18819089,0x4426047,0x542549,0x88054a3,0x6b99,0x3040707,0xa402f01,0x71c2101,0xa0a88b,0x140680e1,0x8089233,0x9203611,0xc66209,0x12281065,0xb02404b]),
(31,#[0x1,0x359e65d,0x541e33d3,0x6c067f51,0x272553ad,0x481ee58f,0x3df51129,0x70397b23,0x192f4c73,0x5b9d1925,0x749142fd,0x4aeb245d,0xba3ae63,0x4d61d3c5,0x3f450e87,0x75b84b49,0x12d21daf,0x6170a2fd,0x23cb86b3,0x4675c5d1,0x3a24d753,0x3f42892f,0x2498b9db,0x4e32f499,0x44de9c0f,0x1488afbd,0x71a77813,0x35caa4e5,0xafe6037,0x4bcc782b,0x3a679ac1])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13121 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13121 basis (-877) (-814)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13121 basis (-813) (-750)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13121 basis (-749) (-686)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13121 basis (-685) (-622)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13121 basis (-621) (-558)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13121 basis (-557) (-494)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13121 basis (-493) (-430)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13121 basis (-429) (-366)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13121 basis (-365) (-302)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13121 basis (-301) (-238)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13121 basis (-237) (-174)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13121 basis (-173) (-110)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13121 basis (-109) (-46)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13121 basis (-45) 18=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13121 basis 19 82=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13121 basis 83 146=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13121 basis 147 210=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13121 basis 211 274=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13121 basis 275 338=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 13121 basis 339 402=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 13121 basis 403 466=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 13121 basis 467 489=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13121x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13121 1502970 1760190820107=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-877)) (u:=489) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-814)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-750)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-686)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-622)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-558)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-494)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-430)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-366)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-302)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-238)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-174)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-110)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-46)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤18
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤82
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤146
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤210
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤274
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤338
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤402
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤466
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
