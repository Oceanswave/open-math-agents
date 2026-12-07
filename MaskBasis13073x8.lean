import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1867773,1114780,1118929,129455,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x7f,0x4a,0x64,0x1c,0x38,0x26,0x52]),
(11,#[0x1,0x19d,0x179,0x647,0x563,0x695,0x297,0x46b,0x627,0x1e9,0x399]),
(13,#[0x1fff,0x1240,0x1820,0x422,0xe00,0x150,0x484,0x848,0x2a0,0x1c,0x1108,0x106,0x92]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x40eab,0x6444f,0x1cb0d,0x29257,0x3d0e1,0x52a59,0x138c7,0x49935,0x47f1,0xfe21,0x2c993,0x631c9,0x1a54b,0x70bd,0x6a495,0x30d39,0x72227,0x55703]),
(23,#[0x7fffff,0x13caa5,0x464eb1,0x68c475,0x746d21,0x411f47,0x3895b1,0x12715d,0x7b2429,0x5e98c1,0x751217,0x41a3d9,0x1bc583,0x6848af,0x3197b,0x1424df,0x3a8e49,0xda91d,0x62f883,0x4b62f,0x2e2317,0xd7263,0x2553c9]),
(29,#[0x1fffffff,0x2834454,0x10321138,0x4e3842,0x9012d60,0x18701602,0x54092a4,0x1201780a,0x6591408,0x12440598,0xb14a804,0xe0e304,0x18cc412,0x4944360,0x1d60004c,0xc8001ae,0x1b08a48,0x1208cc60,0x831c1c0,0x8054a34,0x6680892,0x40a2698,0x1407a012,0x95240a8,0x101a0386,0x1ad2024,0x10871c80,0x7221302,0xa88b050]),
(31,#[0x7fffffff,0x6dd7a042,0x6ca2b22e,0x329f4598,0x6da48c5c,0x5ce628e8,0x1a19c3ea,0x6d0b38cc,0x68f29970,0x67f23a80,0x26e0fc68,0x23d1eba,0x528d56c6,0x105776b4,0x2de250da,0x10fd8396,0x69c1bf08,0x5b0a47b4,0x2d6eea08,0x636ab14a,0x5d78bc40,0x163f0764,0x15c4fe6,0xe994f16,0x331cd0b6,0x57c39858,0x1714673a,0x3a3125b6,0x19a2f94c,0x744d4536,0x4205ebb6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-661) (-598)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-597) (-534)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-533) (-470)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-469) (-406)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-405) (-342)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis (-341) (-278)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis (-277) (-214)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis (-213) (-150)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis (-149) (-86)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis (-85) (-22)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis (-21) 42=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 43 106=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 107 170=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 171 234=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13073 basis 235 298=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13073 basis 299 362=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13073 basis 363 426=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13073 basis 427 490=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13073 basis 491 554=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 13073 basis 555 618=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 13073 basis 619 663=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x8 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 1971093761516=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-661)) (u:=663) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-598)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-534)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-470)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-406)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-342)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-278)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-214)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-150)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-86)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-22)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤42
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤106
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤170
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤234
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤298
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤362
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤426
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤490
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤554
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤618
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
