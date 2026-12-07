import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6568149,682382,338425,313774,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x17,0x1d,0xf,0x1b]),
(7,#[0x7f,0x52,0x26,0x38,0x1c,0x64,0x4a]),
(11,#[0x7ff,0x662,0x686,0x1b8,0x29c,0x16a,0x568,0x394,0x1d8,0x616,0x466]),
(13,#[0x1,0x506,0x9c,0x858,0x152,0xc22,0x1340,0xb2,0x110c,0x12a0,0x684,0xe40,0x1828]),
(17,#[0x1ffff,0x37f6,0x1579e,0xb4fe,0x1c9de,0x16f6a,0x77dc,0x1d9e6,0x1f974,0xba7e,0x19e6e,0xefb8,0x15bda,0x1ee4e,0x1fcb4,0x1e7aa,0x1bfb0]),
(19,#[0x1,0x73ce0,0x2f4aa,0x7ec06,0xcee6,0x35b58,0x2aa9e,0x3b932,0x45e1e,0x16cda,0x5b368,0x787a2,0x4c9dc,0x79554,0x1adac,0x67730,0x6037e,0x552f4,0x73ce]),
(23,#[0x7fffff,0x67885c,0x683bd0,0x561764,0x6dd10a,0x35aec0,0x373c12,0x396b30,0x29a2e6,0x14e1f2,0x5e7288,0x70d45a,0x5a2b0e,0x114e7a,0x4f8728,0x674594,0xcd69c,0x483cec,0x375ac,0x508bb6,0x26e86a,0xbdc16,0x3a11e6]),
(29,#[0x1,0x10c303b0,0x807c528,0xd689900,0x121104ea,0x1bd10840,0x3c9a202,0x1a510268,0x8305c4c,0x119141b0,0xa6a9808,0x42cb406,0x42e820e,0x28702b2,0xa249c48,0x48e4914,0x13503850,0x1c105d08,0x180b4d08,0x4065594,0x360a262,0xc8e8304,0x5902296,0x101164f0,0x8422f6,0x15c82212,0x2645ac,0x528f804,0x37030c2]),
(31,#[0x7fffffff,0x575f1a2,0x55236e26,0x21a3cd3a,0x36760c1e,0x3a0633f8,0x58538d4e,0x6acd30b4,0xa782b7c,0x4312de8e,0xf8d5568,0x4729dd88,0x62d1325e,0x3a427a8e,0x2d88e5b2,0xbfcb320,0x4cd3fd0,0x4da711b4,0x715e425c,0x7a4c8b46,0x11bb94e2,0x16aab1f0,0x717b48c2,0x3ed41e50,0x2d0cb356,0x72b1ca1a,0x1fcc605c,0x78306e6c,0x5cb3c584,0x6476c4aa,0x458faea0])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13457 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13457 basis (-371) (-308)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13457 basis (-307) (-244)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13457 basis (-243) (-180)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13457 basis (-179) (-116)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13457 basis (-115) (-52)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13457 basis (-51) 12=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13457 basis 13 76=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13457 basis 77 140=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13457 basis 141 184=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13457x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13457 1561070 736291664145=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-371)) (u:=184) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-308)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-244)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-180)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-116)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-52)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤12
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤76
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤140
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
