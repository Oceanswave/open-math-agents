import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1836564,103091,1094505,1001887,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x1d,0x1b,0x17,0xf]),
(7,#[0x1,0x4d,0x71,0x55,0x2b,0xf,0x33]),
(11,#[0x7ff,0x6c1,0x28b,0x5a1,0xcd,0x147,0x629,0x331,0x5b,0x515,0x37]),
(13,#[0x1,0x1051,0x1901,0x1421,0xa09,0x191,0xc81,0x4d,0x261,0x415,0x10b,0x27,0x283]),
(17,#[0x1ffff,0x1a59c,0x1e358,0x7af0,0x1bb42,0x1d4ca,0x5fa2,0xcc7c,0x1b2a6,0x19536,0xf8cc,0x117e8,0x14cae,0x10b76,0x3d78,0x6b1e,0xe696]),
(19,#[0x1,0x63ac9,0x6d0e9,0x76307,0x2de61,0x3cb89,0x7a295,0x9977,0x49e2b,0x1257b,0x5ea49,0x54793,0x6e991,0x2945f,0x11d3d,0x67b5,0x60c6f,0x170b7,0x135c7]),
(23,#[0x7fffff,0x62e493,0x3849ad,0x7b10a9,0x4bc471,0x1d3073,0x2ace43,0x4122fb,0x309fa1,0x32ea25,0x2b70f,0x25193b,0x5c98a5,0x70ed41,0x24574d,0x5f90d,0x5f4483,0x427355,0x4e0cb9,0xe23d3,0x1508df,0x35921d,0x492747]),
(29,#[0x1,0x1d3ad5fe,0x1b997f76,0x15f5f2ee,0x1f7f1f1c,0xb3efd76,0x1d8efcde,0x1df6f9cc,0xbfdabf8,0xe3defec,0x17793fb6,0x16dfabda,0x1fda53f6,0x14fffd98,0x1fcbf8f2,0x13c7f4fe,0x66fffca,0x1bf296fe,0x16f57eda,0x1b7f27ba,0xdfdef1c,0x7f56ff4,0xce7dbee,0x1ecfdc6e,0x1bafdf34,0xe3e3fbe,0x1dd3ebea,0x1bbfa676,0x1fead72e]),
(31,#[0x7fffffff,0x39a16ccc,0x1ed2d852,0x426e0fc6,0x53e8b30c,0x496d9d18,0x205d78bc,0x20aeed68,0x670fa8d0,0x5db4205e,0x61d329e2,0x706fc234,0x1d4067f2,0x2ed94564,0x5c519ce8,0x558a5636,0x6c6a51aa,0x17398a3a,0x26a29b74,0x4fe602b8,0x2c43f60e,0x4794cb86,0x7a042dba,0xb15f0e6,0x16b77504,0x3d1eba04,0x18b9b692,0x30cd17ca,0x63f07642,0x4a1b4b78,0x3336859c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-64) (-1)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis 0 63=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis 64 127=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis 128 191=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis 192 255=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis 256 319=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis 320 383=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis 384 447=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis 448 511=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 512 575=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 576 639=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 640 686=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x8 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 883057385301=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-64)) (u:=686) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-1)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤63
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤127
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤191
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤255
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤319
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤383
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤447
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤511
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤575
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤639
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
