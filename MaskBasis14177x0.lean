import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2111890,32533,1337139,784031,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xe,0x16,0x1a,0x1c]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x1,0x665,0x693,0x1f1,0x38d,0x54b,0x52b,0x31d,0xf9,0x497,0x267]),
(13,#[0x1,0xa9,0x443,0x305,0x1085,0x1205,0x39,0x701,0x813,0x843,0x831,0x1089,0x541]),
(17,#[0x1,0x766e,0x1ede,0xa76e,0x51fe,0x1ef24,0x1365e,0x171d6,0x15dd4,0xaeea,0x1ae3a,0x1e9b2,0x93de,0x1fe28,0x1db94,0x1ede0,0x1d9b8]),
(19,#[0x7ffff,0xf0ba,0x4fe4,0x2929e,0x5561a,0x5a16a,0x4c974,0x18f8c,0x62366,0x233cc,0x33cc4,0x66c46,0x31f18,0x2e932,0x5685a,0x586aa,0x79494,0x27f20,0x5d0f0]),
(23,#[0x7fffff,0x5e7a1,0x1566a9,0x698197,0x166669,0x6a1857,0x29c395,0x523c4b,0x163c69,0x72184f,0x689917,0xdc3b1,0xdc3b1,0x689917,0x72184f,0x163c69,0x523c4b,0x29c395,0x6a1857,0x166669,0x698197,0x1566a9,0x5e7a1]),
(29,#[0x1,0x8e28099,0x202e163,0xe11b21,0x14211427,0x189e8041,0x147a409,0x1035820d,0x990241d,0x90889b1,0xa021aa3,0x1038a491,0x41880eb,0x2a41619,0x80428db,0x16c50805,0x61a0951,0x15c04609,0x2494703,0x11561015,0x3644425,0xe090265,0xc106b03,0x40978a1,0x805e47,0x190a210b,0x13621c1,0x11a1d011,0x64051c5]),
(31,#[0x7fffffff,0x34198e6b,0x4a7416c7,0x6e47c20d,0x219c7a35,0x432de0e5,0x78ac207b,0x82b9f93,0x1d4687b1,0x1a9b6a51,0x740a5cb3,0x31a20edd,0x2e809de5,0x51c93369,0x41d5498f,0x14a6ed43,0x42b76529,0x7192ab83,0x16cc938b,0x27b90175,0x3b70458d,0x4d3a502f,0xa56d959,0xde162b9,0x49f9d411,0x5e04351f,0x2707b4c3,0x2c5e3985,0x3043e277,0x63682e53,0x5671982d])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14177 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14177 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14177 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14177 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14177 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14177 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14177 basis 305 368=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14177 basis 369 432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14177 basis 433 496=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14177 basis 497 560=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14177 basis 561 622=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14177x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 14177 1688015 781834272571=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-15)) (u:=622) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤48
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤112
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤176
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤240
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤304
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤368
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤432
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤496
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤560
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
