import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1628623,93713,790970,306267,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x473,0x707,0x19b,0x2b5,0x369,0x16d,0x2d5,0x599,0x60f,0x4e3]),
(13,#[0x1,0xb20,0x628,0x886,0x4e0,0x104a,0x216,0x1a10,0x1482,0x1c8,0x1844,0x518,0x134]),
(17,#[0x1,0x18a3f,0xa577,0x1de49,0x1371d,0x9db9,0xb8eb,0x5e9b,0x183db,0x16f07,0x165e9,0x15c75,0x76e5,0xe3b3,0x49ef,0x1ba95,0x1f147]),
(19,#[0x7ffff,0x9f91,0x5492b,0x259a5,0x3264d,0x7108f,0x1c639,0x42f43,0x4b0d3,0x2e075,0x2e075,0x4b0d3,0x42f43,0x1c639,0x7108f,0x3264d,0x259a5,0x5492b,0x9f91]),
(23,#[0x7fffff,0x338a8e,0x4e4ad4,0x62467c,0x64f930,0x41bf60,0x3c1d70,0x32639c,0x6925aa,0x1e92f0,0x75168a,0x40adda,0x5bb502,0x5168ae,0xf4978,0x55a496,0x39c64c,0xeb83c,0x6fd82,0xc9f26,0x3e6246,0x2b5272,0x7151cc]),
(29,#[0x1fffffff,0x1063838,0x54805e0,0x240d690,0x99d600,0xe10809c,0x1134c102,0x14a80458,0x11160a0a,0x8233182,0x2a04952,0xd01a038,0x18092886,0x9c40c84,0x8923340,0xb31244,0x84c08e4,0x18452406,0x701602c,0x12a48150,0x10633104,0x14141a22,0x688054a,0x1020cb22,0xe40421c,0x1ae640,0x25ac090,0x1e804a8,0x7071820]),
(31,#[0x7fffffff,0x682fe82c,0x7cc00cfa,0x169acb46,0x2af0f544,0x17a4bd0c,0x526d929c,0x25aad23c,0x5d99ba10,0x2d5568cc,0x477b8870,0x51fc5606,0x630c69f2,0x4e4e4738,0x59268dd8,0x41c167e6,0x67e68382,0x1bb1649a,0x1ce27272,0x4f9630c6,0x606a3f8a,0xe11dee2,0x3316aab4,0x85d99ba,0x3c4b55a4,0x3949b64a,0x30bd25e8,0x22af0f54,0x62d35968,0x5f30033e,0x3417f416])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-94) (-31)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-30) 33=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis 34 97=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis 98 161=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis 162 225=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis 226 289=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis 290 353=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis 354 417=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis 418 481=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis 482 545=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis 546 609=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis 610 673=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis 674 737=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 738 796=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 435468623799=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-94)) (u:=796) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-31)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤33
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤97
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤161
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤225
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤289
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤353
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤417
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤481
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤545
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤609
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤673
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤737
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
