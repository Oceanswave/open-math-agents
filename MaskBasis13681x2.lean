import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3850976,175257,652964,263161,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x1,0x1d3,0x12f,0x48f,0x475,0x3a5,0x25d,0x2e3,0x713,0x749,0x4b9]),
(13,#[0x1,0x5a,0x1144,0x1228,0x1818,0xb4,0xc60,0x18c,0xb40,0x606,0x512,0x8a2,0x1680]),
(17,#[0x1,0x5775,0x11d9b,0xb5c7,0x1c1ed,0x12f4d,0x1729d,0x17927,0x1fc51,0x28ff,0x1927b,0xe53b,0xcbd3,0xde0f,0x18eb5,0x166e3,0xbba9]),
(19,#[0x7ffff,0x32de,0x451f4,0x6134e,0x35730,0x18daa,0x79074,0xcbd4,0x5a722,0x72368,0x16c4e,0x44e5a,0x2bd30,0x2e09e,0x55b18,0xceac,0x72c86,0x2f8a2,0x7b4c0]),
(23,#[0x7fffff,0x65b1e,0x452976,0x8377a,0x61371c,0x73c622,0x15954e,0x22cdf0,0x3d035a,0x5ba9a,0x3e0ea4,0x6b4cc8,0x1332d6,0x25707c,0x595da0,0x5ac0bc,0xfb344,0x72a9a8,0x4463ce,0x38ec86,0x5eec10,0x6e94a2,0x78da60]),
(29,#[0x1fffffff,0x11188a22,0x84c0e06,0x1c01c01c,0x2548294,0x7032130,0x1a80015a,0x1ce00e0,0x24c992,0x4993240,0x4a90528,0x4161868,0xa231144,0x1861a082,0xad6a0,0x15ad400,0x10416186,0x8a23114,0x5861a08,0x5282548,0x932648,0x1264c900,0x1c01ce0,0x16a00056,0x3213038,0xa504a90,0xe00e00e,0x181c0c84,0x11144622]),
(31,#[0x7fffffff,0x4c415cfc,0x31f07552,0x502f9a74,0x1f13bb04,0x671e8d50,0x63441dba,0x596cc938,0x47ef021a,0x1cd6d066,0x687b13a8,0x5376a194,0x295b6564,0x3c6d05ca,0x72c32de0,0x77957404,0x202ea9ee,0x7b4c34e,0x53a0b63c,0x26a6da94,0x29856eca,0x15c8de16,0x660b6b38,0x5840f7e2,0x1c93369a,0x5db822c6,0xab178e6,0x20ddc8f8,0x2e59f40a,0x4aae0f8c,0x3f3a8232])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13681 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13681 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13681 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13681 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13681 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13681 basis 166 229=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13681 basis 230 293=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13681 basis 294 338=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13681x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13681 1600209 423623969200=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-90)) (u:=338) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-27)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤37
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤101
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤165
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤229
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤293
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
