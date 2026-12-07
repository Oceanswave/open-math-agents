import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4614642,1004345,456806,125677,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x63a,0x7c4,0x33a,0x2ba,0x27a,0x5e4,0x5d4,0x5cc,0x23e,0x5c6]),
(13,#[0x1,0x305,0x39,0x843,0x541,0x443,0x1205,0x813,0x1089,0xa9,0x1085,0x701,0x831]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x433d4,0x751b0,0x71166,0x3e720,0x14d8e,0x3b434,0x4db50,0x5ae82,0x7a468,0x1625e,0x4175a,0xadb2,0x2c2dc,0x71b28,0x4e7c,0x6688e,0xd8ae,0x2bcc2]),
(23,#[0x1,0xba7b4,0x15cf98,0x6198f6,0x5763e0,0x5b1c5c,0x685796,0x56743a,0x277e28,0x76b44c,0x729b52,0x6c83bc,0x3dc136,0x4ad94e,0x322d6e,0x147ee4,0x5c2e6a,0x69ea16,0x3a38da,0x7c6ea,0x6f1986,0x19f3a8,0x2de5d0]),
(29,#[0x1,0x169a1180,0x9a34a20,0x15720884,0x124e2428,0x19006b44,0x8c8e830,0xd53010a,0xc3086e0,0x4704174,0x1e4d1010,0x22f6042,0x16428702,0x100f8a50,0x289886c,0xd846450,0x2947c02,0x1038509a,0x1081bd10,0x2022c9e,0xba08388,0x1d8430c,0x142032ac,0x305c4c4,0x8b58026,0x5091c92,0x84413aa,0x114b164,0x62165a]),
(31,#[0x1,0x1efc2075,0x6a8bfb1,0x24cdb1d3,0x457dcd81,0x52531ccf,0x4d21f1a7,0x78914e5d,0x70736aa3,0x7a751b9,0x2358725f,0x2bcc70b9,0x75a34c17,0x56b3d489,0x3ad49353,0x7076227d,0x3e446e0f,0x4ac92b5d,0x112bcd6b,0x6832c5af,0x1d0e33d5,0x7a4e1ac5,0x1d8ae5e1,0x4556ce0f,0x3a72891f,0x658f84b3,0x7338ca4b,0x1b3bea3,0x4b8db325,0xdfd1561,0x2e043f79])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-595) (-532)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-531) (-468)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-467) (-404)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-403) (-340)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-339) (-276)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-275) (-212)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-211) (-148)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis (-147) (-84)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 45 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 109 172=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 173 236=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 237 271=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x10 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 2045511365556=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-595)) (u:=271) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-532)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-468)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-404)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-340)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-276)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-212)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-148)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-84)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-20)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤44
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤108
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤172
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤236
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
