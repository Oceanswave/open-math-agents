import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4897801,681608,231689,159286,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x7,0x15,0xb,0x19]),
(7,#[0x7f,0x25,0x19,0x43,0x43,0x19,0x25]),
(11,#[0x7ff,0x38c,0xf8,0x664,0x54a,0x496,0x692,0x52a,0x266,0x1f0,0x31c]),
(13,#[0x1,0x80e,0x254,0x2c8,0x1130,0x42c,0x1062,0x1182,0xd08,0x322,0x4d0,0xa90,0x1c04]),
(17,#[0x1,0x3b37,0x107b7,0x194ed,0x1c51f,0x4f79,0xf4d9,0x15ae3,0x1a95d,0xea57,0x11d6b,0x6cbd,0x7bc9,0x1e28f,0xdca7,0x1b783,0x1b371]),
(19,#[0x7ffff,0x2ab64,0x59c98,0x4e1e2,0x2696a,0x60fc4,0x35e84,0x5c472,0x196cc,0x580be,0x7d01a,0x33698,0x4e23a,0x217ac,0x23f06,0x56964,0x47872,0x1939a,0x26d54]),
(23,#[0x1,0x6e9907,0x69a897,0x522d6b,0x68c39d,0x276669,0x731c4d,0x5ef91,0x2dc1f1,0x15c6ab,0x1c3e69,0x4a585f,0x7a1a53,0x167c39,0x5563a9,0xf83b5,0x9f7a1,0x3238cf,0x1666e5,0x39c317,0x56b44b,0x691597,0x609977]),
(29,#[0x1,0x1502a8a2,0xcc84426,0x471c418,0x12928614,0xf0240f0,0x1090a94a,0xdc01d8,0x8360932,0x193326,0x12a85520,0xe1c2828,0xc431846,0x96d2090,0x3dbc0,0xf6f000,0x2412da4,0x1886308c,0x5050e1c,0x12a8552,0x19332600,0x13241b04,0x6e00ec0,0x14a54242,0x3c0903c,0xa185252,0x608e388,0x190884cc,0x1145502a]),
(31,#[0x1,0x2344bbce,0x4d4f7074,0xba4677c,0x35a235ba,0x7922e63a,0x149f9d70,0x6276f886,0xf33cd4c,0x498cbfc2,0x7e960d4c,0x1e499f54,0x437197aa,0x250beba6,0x7d486a3c,0x5a58df0a,0x50fb1a5a,0x3c5612be,0x65d7d0a4,0x55e98ec2,0x2af99278,0x32b0697e,0x43fd3192,0x32b3ccf0,0x611f6e46,0xeb9f928,0x5c67449e,0x5dac45ac,0x3ee625d0,0x2e0ef2b2,0x73dd22c4])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10753 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10753 basis (-726) (-663)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10753 basis (-662) (-599)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10753 basis (-598) (-535)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10753 basis (-534) (-471)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10753 basis (-470) (-407)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10753 basis (-406) (-343)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10753 basis (-342) (-279)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10753 basis (-278) (-215)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10753 basis (-214) (-151)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10753 basis (-150) (-87)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10753 basis (-86) (-23)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10753 basis (-22) 41=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10753 basis 42 105=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10753 basis 106 169=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10753 basis 170 233=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10753 basis 234 247=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10753x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10753 1115050 414474363427=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-726)) (u:=247) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-663)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-599)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-535)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-471)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-407)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-343)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-279)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-215)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-151)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-87)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-23)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤41
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤105
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤169
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤233
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
