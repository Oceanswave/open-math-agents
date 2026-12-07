import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6883301,930624,203501,138040,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x3,0x5,0x9,0x11]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x1,0x527,0x635,0x15d,0x791,0x4e9,0x173,0x9f,0x3a9,0x2c7,0x64b]),
(13,#[0x1fff,0x1cfa,0x1fc6,0x17bc,0x1abe,0x1bbc,0xdfa,0x17ec,0xf76,0x1f56,0xf7a,0x18fe,0x17ce]),
(17,#[0x1,0x1f7cc,0x1fada,0x6ff6,0xfbe6,0x1fec6,0x15f3e,0x1f57c,0x17eb6,0x1b5fa,0xfabe,0x1f3ea,0x18dfe,0x19f7c,0x1bfd8,0x16d7e,0xcfbe]),
(19,#[0x7ffff,0x1cb51,0x53b09,0x455b1,0x720e9,0x62897,0x34723,0x6065b,0x2f4c1,0x39835,0x2c19d,0x32f5,0x5a607,0x44e2d,0x69147,0x1704f,0xdaa3,0x10dcb,0xad39]),
(23,#[0x7fffff,0x47a638,0x342fc8,0x5193b4,0x5f7048,0x7d8854,0x274792,0x733832,0x22ba6a,0x70f056,0x6ab390,0x24d6b8,0x1d6b24,0x9cd56,0x6a0f0e,0x565d44,0x4c1cce,0x49e2e4,0x2a11be,0x120efa,0x2dc98a,0x13f42c,0x1c65e2]),
(29,#[0x1fffffff,0x1cfb28fe,0xec2ff7c,0x14fc9f7c,0x17f79572,0x1fdce5e2,0x9d7bfd2,0x137be3dc,0x9bbbdae,0x1f159bf6,0x1ebbde86,0x1e6eadf4,0x75fd9ae,0x1f9db6b8,0x1c2dfb7a,0x17b7ed0e,0x75b6e7e,0x1d66feb8,0xbed5d9e,0x185ef75e,0x1bf66a3e,0x1d6f7764,0xef1f7b2,0x12ff7ae4,0x11e9cefe,0x13aa7bfa,0xfbe4fca,0xfbfd0dc,0x1fc537ce]),
(31,#[0x1,0x23815f67,0x195f9417,0x4b06aced,0x439223bf,0x6b6c4723,0x64da5479,0x25ae9f3,0x240fc75d,0x50bce745,0x389f2ca5,0x5d630b71,0x3930b7c9,0xd59a86f,0x5449778d,0x5f88ac1b,0x583511fb,0x31ee922b,0x76159ab1,0x13ed0c9d,0xed0c6bb,0x2534f91d,0x22e73d0b,0x3ae3f025,0x4f975a41,0x1e2a5b27,0x44e236d7,0x7dc449c3,0x373560d3,0x6829fa99,0x66fa81c5])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-806) (-743)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis (-742) (-679)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis (-678) (-615)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis (-614) (-551)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis (-550) (-487)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis (-486) (-423)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis (-422) (-359)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis (-358) (-295)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis (-294) (-231)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis (-230) (-167)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis (-166) (-103)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis (-102) (-39)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis (-38) 25=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 26 89=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 90 153=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 154 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x9 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 1429751645528=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-806)) (u:=176) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-743)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-679)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-615)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-551)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-487)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-423)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-359)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-295)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-231)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-167)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-103)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-39)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤25
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤89
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤153
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
