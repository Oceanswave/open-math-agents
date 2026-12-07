import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2299543,857683,353650,321793,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x7f,0x29,0x49,0x7,0x61,0x13,0x15]),
(11,#[0x7ff,0x2a5,0x499,0x471,0x349,0x40f,0x703,0x12d,0xe3,0x193,0x255]),
(13,#[0x1,0x21a,0x164,0x120a,0x1418,0xe4,0x864,0x984,0x9c0,0x60a,0x1412,0x9a0,0x1610]),
(17,#[0x1ffff,0x6d95,0x14b39,0x131f1,0x18d63,0x1445f,0x1d781,0xea65,0x1b42d,0xd0b7,0x995d,0x7af,0x1e88b,0x11ac7,0x3e33,0x734b,0xa6d9]),
(19,#[0x7ffff,0x7b882,0x2e8ac,0x3648e,0xced8,0x74338,0xe2d6,0x29da2,0x45b4a,0x2e5e,0x7a740,0x52da2,0x45b94,0x6b470,0x1cc2e,0x1b730,0x7126c,0x35174,0x411de]),
(23,#[0x1,0x352e53,0x5e330d,0x7559d,0x27a85b,0x782bb1,0x116b73,0x5a0ba7,0x483bcd,0x2833e7,0x6fc509,0x34e8e3,0x47172d,0x10a3f7,0x67cc15,0x33dc13,0x65d05b,0x4ed689,0xdd41f,0x5a15e5,0x39aae1,0x30cc7b,0x4a74ad]),
(29,#[0x1fffffff,0x3838c10,0x7a012a,0x4b5812,0x1ae64,0x1c720210,0x1140832c,0x128d100a,0x454141a,0x10483198,0xa84a920,0xb0e02c,0x80d8452,0x8e44260,0x92202cc,0xcd01124,0x19089c4,0x12886c04,0xd01c340,0x1254854,0x6630482,0x160a0a88,0x14022c52,0xd3040a2,0x210138e,0x99d6000,0x1206b480,0x15201780,0x20c7070]),
(31,#[0x7fffffff,0xcc16d67,0x14f1b417,0x410f89dd,0x4730ab17,0x434e0f69,0x604351fb,0x6a08c9f9,0x646f0b15,0x15b65645,0x205f34e9,0x576e08b1,0x3901754f,0x1c596cc9,0x78c955c1,0x5d94a615,0x286529bb,0x3aa931f,0x13369a39,0x72ae809d,0xd1076eb,0x172cfa05,0x226a6da9,0x28d0f627,0x1f931057,0x5f8ac207,0x16f072c3,0x68d50ce3,0x3b91f083,0x682d8f29,0x66b68331])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10289 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10289 basis (-1043) (-980)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10289 basis (-979) (-916)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10289 basis (-915) (-852)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10289 basis (-851) (-788)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10289 basis (-787) (-724)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10289 basis (-723) (-660)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10289 basis (-659) (-596)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10289 basis (-595) (-532)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10289 basis (-531) (-468)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10289 basis (-467) (-404)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10289 basis (-403) (-340)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10289 basis (-339) (-276)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10289 basis (-275) (-212)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10289 basis (-211) (-148)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10289 basis (-147) (-84)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10289 basis (-83) (-20)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10289 basis (-19) 44=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10289 basis 45 108=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10289 basis 109 172=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10289 basis 173 236=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10289 basis 237 300=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10289 basis 301 364=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10289 basis 365 428=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10289 basis 429 430=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10289x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10289 1043661 788449585438=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1043)) (u:=430) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-980)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-916)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-852)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-788)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-724)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-660)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-596)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-532)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-468)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-404)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-340)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-276)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-212)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-148)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-84)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-20)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤44
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤108
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤172
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤236
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤300
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤364
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤428
  · exact zone_clear z22 (by omega) h22
  exact zone_clear z23 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
