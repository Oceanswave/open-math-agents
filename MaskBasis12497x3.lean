import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2852150,266997,680056,45309,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0xe,0x16,0x1a,0x1c]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x1,0x54b,0x267,0x38d,0x497,0x1f1,0xf9,0x693,0x31d,0x665,0x52b]),
(13,#[0x1fff,0x139f,0x97f,0x1f4b,0x175d,0x7e7,0x1aed,0xdd7,0x19f9,0xebb,0x14bf,0x1fa5,0x1e73]),
(17,#[0x1ffff,0x3c6b,0x16ed,0x1a22f,0x54db,0x1e331,0xa657,0x103d7,0x59cd,0xce69,0x1af03,0x1a995,0x331f,0x16ca9,0x1d117,0xdda1,0x158f1]),
(19,#[0x1,0x37e0c,0x4a2fa,0x26f52,0x65dc4,0x2b798,0x5938e,0x2e16e,0x3d23a,0x4793a,0x5c9e2,0x5c4bc,0x76874,0x71c9a,0x19ed4,0x23ba6,0x4af64,0x5f452,0x307ec]),
(23,#[0x1,0xfa91e,0x41abdc,0x411f6e,0x6553d8,0x3b8e68,0x751656,0x746db0,0x2d7362,0x14a6de,0x5e9ec0,0x68cc7c,0x3e3316,0x3797a,0x7b6528,0x46ceb4,0xdb62e,0x6a68ae,0x1671dc,0x1bcaa6,0x76f882,0x3bd582,0x7895f0]),
(29,#[0x1fffffff,0x19de73dc,0x1f0fdbf0,0x1fe47fc4,0x1bed57aa,0x1999bdde,0x1ffff090,0x1df3ee38,0x1b3fe6cc,0xfb66df2,0xf5b5b5e,0x96fb7da,0x1faaebaa,0x17d78f1e,0x1edead6a,0x15ad5ede,0x1e3c7afa,0x1575d57e,0x16fb7da4,0x1eb6b6bc,0x13ed9b7c,0xcd9ff36,0x71df3ee,0x243fffe,0x1eef6666,0x157aadf6,0x8ff89fe,0x3f6fc3e,0xef39ee6]),
(31,#[0x7fffffff,0x6ae742a4,0x388cec3a,0x1abaa8d2,0x5ed085e4,0x16e65d12,0x46c8db8c,0x459e407e,0x62b9f610,0x247c718e,0x1379a92c,0x4b74d262,0x716de0d0,0x2f5684b8,0x302297fc,0x41d138be,0x7d1c8b82,0x3fe9440c,0x1d216af4,0xb07b68e,0x464b2ed2,0x34959ec8,0x718e3e24,0x86f9d46,0x7e0279a2,0x31db1362,0x48ba6768,0x27a10b7a,0x4b155d58,0x5c37311c,0x2542e756])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12497 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12497 basis (-181) (-118)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12497 basis (-117) (-54)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12497 basis (-53) 10=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12497 basis 11 74=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12497 basis 75 138=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12497 basis 139 202=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12497 basis 203 266=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12497 basis 267 330=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12497 basis 331 394=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12497 basis 395 458=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12497 basis 459 461=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12497x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12497 1397039 871551618751=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-181)) (u:=461) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-118)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-54)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤10
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤74
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤138
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤202
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤266
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤330
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤394
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤458
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
