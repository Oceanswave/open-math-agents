import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5071061,394085,332407,322438,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0x49,0x61,0x15,0x29,0x7,0x13]),
(11,#[0x1,0x35c,0x1f2,0x2e6,0x52e,0x792,0x49e,0x74a,0x674,0x4f8,0x3ac]),
(13,#[0x1,0x1ff8,0x1fea,0x1fb6,0x1eee,0x1bde,0xfbe,0x1f7c,0x1ef6,0x1dde,0x1b7e,0x15fe,0x7fe]),
(17,#[0x1,0x7f8a,0x14aee,0x127bc,0xdc76,0x1ca76,0x1c75a,0x1b2f4,0x3dbc,0xf6f0,0xbd36,0x16b8e,0x1b94e,0x1b8ec,0xf792,0x1dd4a,0x147f8]),
(19,#[0x1,0x4726b,0x616e5,0x7831b,0x6d433,0xe9e9,0x7a945,0x191dd,0x28f27,0x137a9,0x15ec9,0x64f15,0x3b899,0x2295f,0x17971,0x4c2b7,0x58c1f,0x27687,0x564e3]),
(23,#[0x7fffff,0x35aec0,0x5e7288,0x674594,0x26e86a,0x683bd0,0x396b30,0x5a2b0e,0x483cec,0x3a11e6,0x6dd10a,0x14e1f2,0x4f8728,0x508bb6,0x67885c,0x373c12,0x70d45a,0xcd69c,0xbdc16,0x561764,0x29a2e6,0x114e7a,0x375ac]),
(29,#[0x1,0x128403e2,0x8275484,0xf268808,0x131060b8,0x13010a6a,0x2e820e2,0x85124e2,0x1c284d40,0x2d34230,0x86c144c,0x52c5902,0x422f604,0x1322d6,0x610dc0c,0xc0ec218,0x1ad13200,0x81bd108,0x10268d28,0xc8a0d84,0x310b2d0,0xac850e,0x11c92284,0x11c105d0,0x15942032,0x7418232,0x404593c,0x84ab904,0x11f00852]),
(31,#[0x7fffffff,0x3255707c,0x1f083772,0x22c6bb70,0x7bf1584,0x7237858a,0x4d4db528,0x707b4c34,0x13bcaba,0xb94f1b4,0x6a194a6e,0x6b68331c,0x65b324e2,0xce3d1aa,0x3a502f9a,0x73f2620a,0x50464fce,0x59f40a5c,0x558bc730,0x4724cda6,0x38cc16d6,0x76529856,0x2d8f29d0,0x5d53dc80,0x2c32de0e,0x14adb2b2,0x51a1ec4e,0x21a8fde0,0xedd6344,0x4eec10f8,0x3e0eaa4c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-288) (-225)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-224) (-161)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-160) (-97)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis 32 95=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis 96 159=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis 160 223=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis 224 243=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x10 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1310129153199=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-288)) (u:=243) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-225)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-161)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-97)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-33)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤31
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤95
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤159
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤223
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
