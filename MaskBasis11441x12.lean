import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1707306,1057127,729240,238903,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x6c,0x78,0x56,0x6a,0x1e,0x36]),
(11,#[0x1,0x52d,0x671,0x355,0x783,0x4d9,0x1b3,0x41f,0x2ad,0xe7,0x34b]),
(13,#[0x1fff,0x1e6e,0x1ef4,0x6fe,0x1fb2,0x1d7c,0x15f6,0x1bea,0xfae,0x137e,0x1fd8,0xbde,0x1d9e]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x6b47,0x5129d,0x4417b,0x66171,0x22da5,0x31745,0x4c0db,0x39781,0x59239,0x1c49b,0x1e9d,0x5b033,0x22e8d,0x25b45,0xe867,0x5e823,0x3948b,0x62d61]),
(23,#[0x7fffff,0x715954,0x6b1332,0x1e7446,0x2d8f06,0x166f82,0x12b83e,0x19c764,0x5da294,0xd69e8,0x57682c,0x7bb042,0x420dde,0x3416ea,0x1796b0,0x2945ba,0x26e398,0x7c1d48,0x41f668,0x60f1b4,0x622e78,0x4cc8d6,0x2a9a8e]),
(29,#[0x1fffffff,0xdeeec9d,0x16dae3f3,0x12f17f73,0x1ca7df27,0x1cbed5d9,0x1d77bd0d,0x10bfdf1d,0x1bd724bf,0xd0ebdbf,0x1b937be3,0x1bf8a6f9,0xfd9a8fb,0xfecd71d,0x19572bfb,0x17f53aa7,0xe3acdfd,0x17c566fd,0x7d947f7,0x11f7b277,0x1f6f5c2d,0x1f493af7,0xe3eff43,0xc2f7baf,0x6eadf4f,0x193ef94f,0x13bfa3d3,0x13f1d6db,0xe4ddded]),
(31,#[0x7fffffff,0x1e58c98d,0x52e962d1,0x25696a55,0x360cf983,0x103afd7,0x1c663993,0x4a35d629,0x5f6940a5,0xe071d57,0x4457511f,0x7ec4848d,0x7e1692d,0x7c889f81,0x719c0e63,0x4936554d,0x32aa6c93,0x4670398f,0x1f9113f,0x349687e1,0x3121237f,0x788aea23,0x6ab8e071,0x250296fb,0x146bac53,0x499c6639,0x6bf5c081,0x419f306d,0x2a5696a5,0xb46974b,0x31931a79])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis (-935) (-872)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis (-871) (-808)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis (-807) (-744)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis (-743) (-680)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis (-679) (-616)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis (-615) (-552)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis (-551) (-488)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis (-487) (-424)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis (-423) (-360)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis (-359) (-296)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11441 basis (-295) (-232)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11441 basis (-231) (-168)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11441 basis (-167) (-104)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11441 basis (-103) (-40)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11441 basis (-39) 24=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11441 basis 25 88=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11441 basis 89 152=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11441 basis 153 216=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11441 basis 217 280=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11441 basis 281 344=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11441 basis 345 408=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11441 basis 409 472=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 11441 basis 473 536=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 11441 basis 537 600=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 11441 basis 601 645=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x12 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 1366961613953=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-935)) (u:=645) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-872)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-808)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-744)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-680)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-616)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-552)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-488)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-424)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-360)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-296)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-232)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-168)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-104)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-40)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤24
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤88
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤152
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤216
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤280
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤344
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤408
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤472
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤536
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤600
  · exact zone_clear z23 (by omega) h23
  exact zone_clear z24 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
