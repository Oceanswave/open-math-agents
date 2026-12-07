import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2294295,1010293,416899,356732,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0x4d,0x71,0x55,0x2b,0xf,0x33]),
(11,#[0x1,0x2c7,0x9f,0x4e9,0x15d,0x527,0x64b,0x3a9,0x173,0x791,0x635]),
(13,#[0x1fff,0x1084,0x812,0x540,0x304,0x700,0x1088,0x442,0x38,0x830,0xa8,0x1204,0x842]),
(17,#[0x1ffff,0x2fa3,0x1462f,0x1a4b9,0x8c5f,0x14973,0xe749,0x92e7,0x317d,0xfa31,0x19d25,0x4b9d,0x13a4b,0x1e8c5,0x7497,0x1d18b,0x117d1]),
(19,#[0x7ffff,0x347a4,0x5e612,0xad74,0x62b86,0x136d4,0x11d9a,0x76868,0x7c09c,0x4d8e2,0x471b2,0x3903e,0x1616e,0x59b88,0x2b6c8,0x61d46,0x2eb50,0x4867a,0x25e2c]),
(23,#[0x1,0x20ef36,0x5d05bc,0x4b94da,0x33e750,0x5a2676,0x30dbc6,0x4277e2,0x1f1ba8,0x743aac,0x369d1c,0x6d0af2,0x4f50b6,0x38b96c,0x355c2e,0x15d8f8,0x47ee42,0x63db0c,0x6e645a,0xae7cc,0x5b29d2,0x3da0ba,0x6cf704]),
(29,#[0x1fffffff,0x2a22c14,0x4722130,0x421c72,0x481ad20,0x1c340680,0x1509524,0x1009501e,0x4d3040a,0x44919a,0xa946880,0x18e0e020,0x1198c12,0xd845240,0x1900035c,0xeb00026,0x92886c,0x120c6620,0x101c1c6,0x458a54,0x16624880,0x140832c8,0x1e02a402,0x92a42a0,0x580b0e,0x12d6048,0x138e1080,0x3211388,0xa0d1150]),
(31,#[0x7fffffff,0x4315cfb,0x11705f47,0x60279a2f,0x13573a15,0x631c91f1,0x69440c7f,0x18ed89b1,0x74e233b,0x1a92c26f,0x690b57a1,0x5122e99d,0x28d23575,0x3a69314b,0x42c1eda3,0x37a4f421,0x42f25ed,0x45b78343,0x528c965d,0x2eac4b15,0x3997448b,0x5ead097,0x76434959,0x5cc472e1,0xd91b719,0x7e302297,0xf8938c7,0x285ceac9,0x7459e407,0x62fa0e89,0x5f3a8c21])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-1017) (-954)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-953) (-890)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-889) (-826)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-825) (-762)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-761) (-698)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-697) (-634)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis (-633) (-570)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis (-569) (-506)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis (-505) (-442)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis (-441) (-378)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis (-377) (-314)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis (-313) (-250)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis (-249) (-186)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis (-185) (-122)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis (-121) (-58)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis (-57) 6=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 7 70=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 71 134=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 135 198=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10961 basis 199 262=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10961 basis 263 326=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10961 basis 327 390=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10961 basis 391 419=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x10 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 911956210402=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1017)) (u:=419) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-954)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-890)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-826)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-762)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-698)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-634)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-570)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-506)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-442)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-378)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-314)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-250)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-186)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-122)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-58)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤6
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤70
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤134
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤198
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤262
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤326
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤390
  · exact zone_clear z21 (by omega) h21
  exact zone_clear z22 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
