import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1864147,971227,610760,29547,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x7ff,0x607,0x295,0x169,0x199,0x463,0x463,0x199,0x169,0x295,0x607]),
(13,#[0x1fff,0x17d5,0x19bb,0x1d73,0xf4f,0xfd3,0x1f8d,0xc7f,0x12fd,0x1cbd,0x13af,0x1767,0xafb]),
(17,#[0x1,0x15fad,0x1ccfb,0x1e7d5,0xfd6d,0x19f57,0x1fb1b,0x1f637,0x13ef9,0x7df3,0x1b1bf,0x1637f,0x1abe7,0xdafd,0xaf9f,0x17ccf,0xd7eb]),
(19,#[0x1,0x2ee26,0x48e9e,0xe9da,0x6495e,0x637e0,0x15bcc,0x1e4ea,0x3935c,0x452be,0x7d4a2,0x3ac9c,0x57278,0x33da8,0x7ec6,0x7a926,0x5b970,0x79712,0x64774]),
(23,#[0x7fffff,0x751c92,0x7a6306,0x32758c,0x2f883c,0x347b30,0x1b487a,0x118bae,0x48afd0,0x2b62e2,0x4f252a,0x26f942,0x429f64,0x54a4f2,0x4746d4,0xbf512,0x75d188,0x5e12d8,0xcde2c,0x3c11f4,0x31ae4c,0x60c65e,0x4938ae]),
(29,#[0x1fffffff,0xe3afecd,0x17f47a73,0x18f726f7,0x1deebd85,0xc2ff7c7,0xe16fdbd,0x53ef93f,0xfdbe2b3,0xeec9d6f,0x179572bf,0x1adb73f1,0x17f14df3,0x1d3cdd5b,0x15c92ff7,0x1bfd24eb,0x16aecf2f,0x13eca3fb,0x3f3b6d7,0x1f53aa7b,0x1dae4ddd,0x1351f6fd,0x1f27df29,0xf6fda1d,0x18fbfd0d,0x86f5def,0x1bd93bc7,0x13978bfb,0xcdfd71d]),
(31,#[0x7fffffff,0x31c91f1c,0xb57a1d2,0x4f4216f4,0x448b732e,0x297fc604,0x21be7518,0x526ae742,0x352584de,0x583db470,0x58962aba,0x36e32364,0x1d138be8,0x45f809e6,0x761d388c,0x6e9a4c52,0x4a325976,0x311cb86e,0x67901fa2,0x17d1c8b8,0x26c4c76c,0x5d54691a,0xe2dbc1a,0x7b21a4ac,0x42e7564a,0x18ae7d84,0x2063fe94,0x74ced122,0x2f6842f2,0x4b85ead0,0x38f8938c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10529 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10529 basis (-1103) (-1040)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10529 basis (-1039) (-976)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10529 basis (-975) (-912)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10529 basis (-911) (-848)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10529 basis (-847) (-784)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10529 basis (-783) (-720)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10529 basis (-719) (-656)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10529 basis (-655) (-592)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10529 basis (-591) (-528)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10529 basis (-527) (-464)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10529 basis (-463) (-400)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10529 basis (-399) (-336)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10529 basis (-335) (-272)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10529 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10529 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10529 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10529 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10529 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10529 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10529 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10529 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 10529 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 10529 basis 305 368=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 10529 basis 369 432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 10529 basis 433 496=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 10529 basis 497 560=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z26 : zone data 10529 basis 561 624=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z27 : zone data 10529 basis 625 688=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z28 : zone data 10529 basis 689 693=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10529x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10529 1080390 896162503294=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-1103)) (u:=693) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-1040)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-976)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-912)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-848)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-784)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-720)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-656)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-592)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-528)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-464)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-400)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-336)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-272)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤(-208)
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤(-144)
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤(-80)
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤(-16)
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤48
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤112
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤176
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤240
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤304
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤368
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤432
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤496
  · exact zone_clear z24 (by omega) h24
  by_cases h25 : n≤560
  · exact zone_clear z25 (by omega) h25
  by_cases h26 : n≤624
  · exact zone_clear z26 (by omega) h26
  by_cases h27 : n≤688
  · exact zone_clear z27 (by omega) h27
  exact zone_clear z28 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
