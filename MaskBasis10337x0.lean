import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3140709,764011,303395,198518,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x1d,0x1b,0x17,0xf]),
(7,#[0x7f,0x52,0x26,0x38,0x1c,0x64,0x4a]),
(11,#[0x1,0x732,0x7a4,0x13e,0x6b8,0x2ea,0x574,0x1d6,0x7c8,0x25e,0x4ce]),
(13,#[0x1fff,0xc10,0x380,0x1090,0x2a,0x888,0x902,0x1024,0x444,0x1500,0x242,0x70,0x20c]),
(17,#[0x1,0xa3fc,0x17752,0x9ef2,0x19b8e,0xedca,0x75ae,0xd97a,0x1e0f6,0x1bc1e,0x17a6c,0x1d6b8,0x14edc,0x1c766,0x13de4,0x12bba,0xff14]),
(19,#[0x1,0x25576,0x19736,0x6b878,0x52d36,0x3e6e,0x29de8,0x563b8,0x3259e,0x7f282,0x414fe,0x79a4c,0x1dc6a,0x17b94,0x767c0,0x6cb4a,0x1e1d6,0x6ce98,0x6eaa4]),
(23,#[0x7fffff,0x1aac27,0x528c9d,0x41cce9,0x7249d1,0x9077d,0x7056e1,0x447197,0x6b5921,0x7c8685,0x159751,0x442a7d,0x3e5423,0xae9a9,0x21613f,0x49ad7,0x698e23,0x76a0f,0x3ee091,0xb924f,0x173383,0x39314b,0x643559]),
(29,#[0x1,0x13aa422,0x4182e26,0x1041c42e,0x4d40e14,0xa2621b0,0x1810845e,0x18610dc,0xd68990,0x409a34a,0x62165a0,0x1c922848,0xa101956,0x1164f080,0x10a51f0,0x3e29420,0x43c9a2,0x1aa60214,0x485124e,0x169a118,0x14b16408,0x2645ac0,0xec21860,0x1e884206,0x3611914,0xa1c0ac8,0x1d08e082,0x191d0608,0x11095720]),
(31,#[0x7fffffff,0x18a3f5b,0x55791cd,0x4d1417ad,0x4123727b,0x69d8c22d,0x21b74671,0x3660abc3,0x35061d4f,0x79a98661,0x7886a6d1,0x148b2977,0x18169f2b,0x41396957,0x4e6d7805,0x3e08ced1,0xb73107d,0x201eb673,0x6a969c83,0x54f96819,0x6e94d129,0xb65611f,0x661959f,0x72b860ad,0x43d5066d,0xe62ed85,0x34431b97,0x5e4ec483,0x35e828b3,0x3389eaa1,0x5afc5181])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10337 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10337 basis (-916) (-853)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10337 basis (-852) (-789)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10337 basis (-788) (-725)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10337 basis (-724) (-661)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10337 basis (-660) (-597)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10337 basis (-596) (-533)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10337 basis (-532) (-469)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10337 basis (-468) (-405)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10337 basis (-404) (-341)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10337 basis (-340) (-277)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10337 basis (-276) (-213)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10337 basis (-212) (-149)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10337 basis (-148) (-85)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10337 basis (-84) (-21)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10337 basis (-20) 43=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10337 basis 44 107=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10337 basis 108 171=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10337 basis 172 235=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10337 basis 236 299=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10337 basis 300 363=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10337 basis 364 364=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10337x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10337 1050973 288129442022=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-916)) (u:=364) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-853)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-789)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-725)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-661)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-597)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-533)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-469)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-405)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-341)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-277)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-213)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-149)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-85)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-21)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤43
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤107
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤171
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤235
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤299
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤363
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
