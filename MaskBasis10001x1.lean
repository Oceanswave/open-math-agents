import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨19820033,299950,49997,31198,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x7ff,0x199,0x169,0x607,0x463,0x295,0x295,0x463,0x607,0x169,0x199]),
(13,#[0x1,0xeef,0x16f7,0x3ff,0x1db7,0x1e7d,0x157f,0x1fab,0xf9f,0x1b6f,0x1ff1,0x1bdb,0x1ddd]),
(17,#[0x1,0xcfbe,0x16d7e,0x1bfd8,0x19f7c,0x18dfe,0x1f3ea,0xfabe,0x1b5fa,0x17eb6,0x1f57c,0x15f3e,0x1fec6,0xfbe6,0x6ff6,0x1fada,0x1f7cc]),
(19,#[0x7ffff,0x62897,0x2c19d,0x1704f,0x1cb51,0x34723,0x32f5,0xdaa3,0x53b09,0x6065b,0x5a607,0x10dcb,0x455b1,0x2f4c1,0x44e2d,0xad39,0x720e9,0x39835,0x69147]),
(23,#[0x1,0xbbac6,0x44da9e,0x652c7c,0x6461f6,0x495ee8,0x783758,0x5ee198,0x29753c,0x1797c4,0x74d662,0x5289fc,0x3f914a,0x466b2e,0x23e9e8,0x3cae94,0x19877a,0x1aec1e,0x177a92,0x6f8626,0x3e34a6,0x795b22,0x635dd0]),
(29,#[0x1fffffff,0x138e1080,0x92a42a0,0x16624880,0x120c6620,0x1900035c,0x18e0e020,0x4d3040a,0x1c340680,0x4722130,0xa0d1150,0x12d6048,0x1e02a402,0x458a54,0x92886c,0xd845240,0xa946880,0x1009501e,0x481ad20,0x2a22c14,0x3211388,0x580b0e,0x140832c8,0x101c1c6,0xeb00026,0x1198c12,0x44919a,0x1509524,0x421c72]),
(31,#[0x7fffffff,0x2554ad2d,0x4c732671,0x6381c755,0x24b43f0b,0x1b2aa6c9,0x781f9113,0x6a23f115,0xd758a65,0x5b067cc1,0x469e58c9,0x174b168d,0x6b8103af,0x140a5bed,0x7d89091b,0x4c7c6703,0x40e63e33,0x589091bf,0x37da5029,0x75c081d7,0x3168d2e9,0x131a7963,0x33e60db,0x2651aeb1,0x288fc457,0x4889f81f,0x136554d9,0x50fc2d25,0x2ae381c7,0xe64ce33,0x34b52aa5])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-397) (-334)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-333) (-270)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis (-269) (-206)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis (-205) (-142)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis (-141) (-78)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis (-77) (-14)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis (-13) 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis 51 66=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 937937584390=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-397)) (u:=66) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-334)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-270)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-206)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-142)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-78)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-14)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤50
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
