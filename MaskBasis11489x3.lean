import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1600909,860503,667328,520839,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0xc,0x12,0x12,0xc]),
(7,#[0x7f,0x32,0xe,0x2a,0x54,0x70,0x4c]),
(11,#[0x7ff,0x28b,0xcd,0x629,0x5b,0x37,0x6c1,0x5a1,0x147,0x331,0x515]),
(13,#[0x1fff,0xe7d,0x17f1,0x12f7,0x1dab,0x1cdd,0x1d37,0x1b2f,0xecf,0x156f,0x1bd3,0x3fb,0xf9d]),
(17,#[0x1ffff,0xaf3d,0x1277b,0x1bee1,0x1974f,0x1cdd9,0xf6ab,0x5a7f,0x1b0df,0x1ec37,0x1f969,0x155bd,0x6ecf,0x1cba7,0x1df7,0x17b93,0xf3d5]),
(19,#[0x7ffff,0x45d15,0x3033b,0x35871,0x5a545,0x2740f,0xb729,0x4730b,0x33893,0x6f411,0x82f7,0x491cd,0x50ce3,0x14ed1,0x702e5,0x22a5b,0xe1ad,0x5cc0d,0x28ba3]),
(23,#[0x1,0x4576a6,0x34663e,0x39a1dc,0x1e257c,0x6c5c36,0xbd3d8,0x53d8ca,0x13bd58,0x675a46,0x78a536,0x47dba0,0x5dbe2,0x6ca51e,0x625ae6,0x1abdc8,0x531bca,0x1bcbd0,0x6c3a36,0x3ea478,0x3b859c,0x7c662c,0x656ea2]),
(29,#[0x1,0x110170b1,0x1d084509,0x428f481,0x1a990241,0x35010d5,0x15906203,0x16d00851,0xa261a09,0x103124a3,0x128d911,0xc0d820d,0x1c8e0805,0x1c109b1,0x8e29901,0x2651c5,0x36420e1,0x8041c4f,0xc106c0d,0x226c521,0x11492303,0x4161915,0x28402db,0x1011826b,0xac202b1,0x902657,0x4bc509,0x428842f,0x343a023]),
(31,#[0x7fffffff,0x15847c5b,0x17729165,0x40c51fad,0x432b3e19,0x79598169,0x2155e473,0x3860ade5,0x255e09cb,0x59a282f5,0x6a8336c3,0x700b39b5,0x5c123727,0x18bb6147,0x4ed17c11,0x374ec611,0x86372ed,0x83e8b73,0x6286dd19,0x64ec483b,0x2d9cd00f,0x436cc157,0x2f41459b,0x53907aa5,0x27b5061d,0x4e27aa85,0x16819a9f,0x187cd4c3,0x35f8a303,0x26894ee9,0x5a3e21a9])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11489 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11489 basis (-752) (-689)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11489 basis (-688) (-625)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11489 basis (-624) (-561)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11489 basis (-560) (-497)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11489 basis (-496) (-433)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11489 basis (-432) (-369)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11489 basis (-368) (-305)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11489 basis (-304) (-241)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11489 basis (-240) (-177)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11489 basis (-176) (-113)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11489 basis (-112) (-49)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11489 basis (-48) 15=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11489 basis 16 79=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11489 basis 80 143=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11489 basis 144 207=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11489 basis 208 271=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11489 basis 272 335=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11489 basis 336 399=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11489 basis 400 463=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11489 basis 464 527=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11489 basis 528 583=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11489x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11489 1231468 1110027347612=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-752)) (u:=583) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-689)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-625)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-561)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-497)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-433)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-369)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-305)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-241)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-177)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-113)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-49)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤15
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤79
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤143
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤207
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤271
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤335
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤399
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤463
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤527
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
