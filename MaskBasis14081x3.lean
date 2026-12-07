import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨11506193,1145917,227754,149507,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0xa,0x6,0x18,0x14]),
(7,#[0x1,0x71,0x2b,0x33,0x4d,0x55,0xf]),
(11,#[0x7ff,0x2b4,0x598,0x472,0x368,0x60e,0x706,0x16c,0x4e2,0x19a,0x2d4]),
(13,#[0x1fff,0x54,0x1110,0x1060,0x908,0x490,0x1c00,0xe,0x248,0x424,0x182,0x222,0xa80]),
(17,#[0x1ffff,0x6fec,0x15e7a,0x1a7f2,0x9dee,0x1ed56,0x1f70e,0xf376,0x174fc,0xfcba,0x1bb3c,0x1c3be,0x1aade,0x1dee4,0x13f96,0x179ea,0xdfd8]),
(19,#[0x7ffff,0x235e8,0x1d4e2,0x6aa26,0x7e26,0x19b4c,0x68c9c,0x5a934,0x406be,0x1e1ca,0x53878,0x7d602,0x2c95a,0x39316,0x32d98,0x647e0,0x64556,0x472b8,0x17ac4]),
(23,#[0x7fffff,0x18e23d,0x685f9,0x49da51,0x117dc1,0x58854f,0x6493a3,0x667065,0x53522b,0x5c3c15,0x3390d5,0x6126b5,0x2d6487,0x2b09cd,0x283c3b,0x544acb,0x260e67,0x45c927,0x72a11b,0x3be89,0xa5b93,0x1fa161,0x3c4719]),
(29,#[0x1,0x11c100bc,0x80ac558,0x428db40,0x12111362,0x13d08450,0x11c53202,0x12f14240,0x9251c0c,0x191520b0,0x83a9902,0x46c841c,0xd0e808c,0x6c106b0,0x1826b808,0x4075906,0x35820d8,0xc405c2c,0xe084d88,0x10265704,0x3412a26,0xc0e2924,0x90a3d2,0x101328e2,0x28842f2,0x11b22212,0xb6c508,0x6a8d404,0xf4020e2]),
(31,#[0x7fffffff,0x38c7247c,0xe90b57a,0x42de93d0,0x45b99744,0x52ff8c08,0x610df3a8,0x742a4d5c,0x61379a92,0x3db470b0,0x6258aaea,0x236e3236,0x7d0744e2,0x4f345f8,0x3a7119d8,0x74d26296,0x69464b2e,0x1b988e5c,0x1fa2cf20,0x4722e0be,0x6c4c76c4,0x57551a46,0xd0e2dbc,0x4959ec86,0x3ab2542e,0x15cfb086,0x1031ff4a,0x22e99da2,0xbc97b42,0x5ead0970,0x3e24e31c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14081 basis (-544) (-481)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14081 basis (-480) (-417)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14081 basis (-416) (-353)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14081 basis (-352) (-289)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14081 basis (-288) (-225)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14081 basis (-224) (-161)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14081 basis (-160) (-97)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14081 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14081 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14081 basis 32 95=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14081 basis 96 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14081x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 14081 1670899 528252075045=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-544)) (u:=108) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-481)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-417)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-353)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-289)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-225)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-161)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-97)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-33)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤31
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤95
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
