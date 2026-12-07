import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨13023579,884996,127803,95822,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x12,0xc,0xc,0x12]),
(7,#[0x7f,0x26,0x1c,0x4a,0x52,0x38,0x64]),
(11,#[0x7ff,0x383,0xad,0x42d,0x459,0xa7,0x651,0x1a3,0x343,0x351,0x41d]),
(13,#[0x1,0x48a,0xc6,0x318,0x1016,0xa24,0x168,0x5a0,0x914,0x1a02,0x630,0x18c0,0x1448]),
(17,#[0x1ffff,0x163c6,0x1da16,0x45fa,0xa9b6,0x7c66,0x15d4c,0xf5e0,0x16734,0xb39a,0x1ebc,0xcaea,0x198f8,0x1b654,0x17e88,0x1a16e,0x18f1a]),
(19,#[0x1,0x37c58,0xb3ea,0x67e12,0x55ce4,0x2bb1a,0x683ae,0x2a33e,0x2763a,0x3791a,0x589ec,0x5c6e4,0x7cc54,0x75c16,0x58dd4,0x273aa,0x487e6,0x57cd0,0x1a3ec]),
(23,#[0x1,0x36461f,0x1e2975,0xa53f9,0x43bd19,0x71a533,0x5dd63,0x224af7,0x710bcb,0x2cba33,0x3b078d,0x656c8b,0x5136a7,0x31e0dd,0x4c5d35,0x53d08f,0x6f5245,0x46bba1,0x4ca58f,0x18bdc3,0x1fca51,0x2e9479,0x78626d]),
(29,#[0x1,0xbefa79e,0x63fe3fe,0x1beb5f6a,0x14a57ffe,0x18ff8ff8,0x1b7fb66c,0x1ab7d6be,0x1dd775dc,0x1dceebba,0xa57ffea,0x19f8fcde,0xf3cbefa,0x7e6f67e,0x1b366dfe,0x1fed9b36,0x1f9bd9f8,0x17df4f3c,0x1ecfc7e6,0x15fffa94,0x1775dcee,0xeebbaee,0x1f5afb56,0xd9b7fb6,0x7fc7fc6,0x1fffa94a,0x15beb5f6,0x1ff1ff18,0x1e797df4]),
(31,#[0x7fffffff,0x3514dba2,0x5b674624,0x2be1cc2c,0x329e2c3a,0x3b2163f0,0x58daac52,0xa47b4b6,0xe5887ec,0x420aeed6,0x1e8f5d02,0x75019fc8,0x66d0b38c,0x398a3a2e,0x4598653e,0xb6ebd02,0x40bd76d0,0x7ca619a2,0x745c519c,0x31cd0b66,0x13f980ae,0x40baf178,0x6b775042,0x37e11a70,0x6d2de250,0x4a355b1a,0xfc684dc,0x5c34794c,0x343387d4,0x2462e6da,0x45db28ac])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12049 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12049 basis (-670) (-607)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12049 basis (-606) (-543)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12049 basis (-542) (-479)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12049 basis (-478) (-415)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12049 basis (-414) (-351)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12049 basis (-350) (-287)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12049 basis (-286) (-223)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12049 basis (-222) (-159)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12049 basis (-158) (-95)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12049 basis (-94) (-31)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12049 basis (-30) 33=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12049 basis 34 96=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12049x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 12049 1322593 1228815634789=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-670)) (u:=96) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-607)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-543)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-479)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-415)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-351)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-287)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-223)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-159)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-95)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-31)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤33
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
