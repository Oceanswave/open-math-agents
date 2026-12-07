import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1360807,960972,1010951,226972,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x7f,0x70,0x2a,0x32,0x4c,0x54,0xe]),
(11,#[0x1,0x3a6,0x4bc,0x47c,0x758,0x4ae,0x752,0x1ae,0x3e2,0x3d2,0x65c]),
(13,#[0x1,0x226,0x434,0x4e,0x590,0x1460,0x1054,0xa82,0x18a,0x268,0x1c80,0xb08,0x1910]),
(17,#[0x1,0x15dd4,0x1d9b8,0x171d6,0x1ede0,0x1365e,0x1db94,0x1ef24,0x1fe28,0x51fe,0x93de,0xa76e,0x1e9b2,0x1ede,0x1ae3a,0x766e,0xaeea]),
(19,#[0x1,0x2f9a1,0x1cea9,0x2e0b7,0x46e4b,0x7234d,0xcf95,0x58d2b,0x612cf,0xb0df,0x7b0d1,0x73487,0x54b1b,0x29f31,0x32c4f,0x52763,0x6d075,0x15739,0x59f5]),
(23,#[0x1,0x79a0b3,0x2ac78d,0x73d80d,0x1dc8f1,0x1c396d,0x6a0af3,0x5532ad,0x42f7a1,0x5a6665,0x43b45b,0x20bb37,0x6cdd05,0x5a2dc3,0x26665b,0x5ef43,0x354cab,0x4f5057,0x369c39,0xf13b9,0x301bcf,0x31e355,0x4d059f]),
(29,#[0x1,0x11826b80,0x1c4f4020,0xd606c10,0x1a8086a8,0x1d0118d0,0x16d8a100,0x8d90838,0xa364442,0x907532,0xbc85108,0x82c322a,0xca38a02,0x9470312,0x2428f48,0x4bc5090,0x123038a4,0x1014714c,0x15130d04,0x42284f4,0x132b8240,0x10889b14,0x70426c4,0x2146da,0x2c6202e,0x5584056,0x20d81ac,0x100bc8e,0x759062]),
(31,#[0x1,0x42e145fb,0x3019fd47,0x5126ba9b,0x5f511297,0x465e9333,0x6746496d,0x53bc09f1,0x23ae6317,0x18f0572f,0x612d27ad,0x4f32e835,0x386b3479,0x2a75a9c9,0x224bdfa1,0x3d91f039,0x1c0f89bd,0x5fbd245,0x1395ae55,0x1e2cd61d,0x2c174cf3,0x35e4b487,0x74ea0f19,0x68c675c5,0xf903dcb,0x369262e7,0x4cc97a63,0x69488afb,0x595d648b,0x62bf980d,0x5fa28743])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11681 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11681 basis (-799) (-736)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11681 basis (-735) (-672)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11681 basis (-671) (-608)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11681 basis (-607) (-544)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11681 basis (-543) (-480)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11681 basis (-479) (-416)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11681 basis (-415) (-352)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11681 basis (-351) (-288)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11681 basis (-287) (-224)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11681 basis (-223) (-160)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11681 basis (-159) (-96)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11681 basis (-95) (-32)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11681 basis (-31) 32=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11681 basis 33 96=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11681 basis 97 160=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11681 basis 161 224=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11681 basis 225 288=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 11681 basis 289 352=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 11681 basis 353 416=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 11681 basis 417 480=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 11681 basis 481 544=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 11681 basis 545 608=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z22 : zone data 11681 basis 609 672=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z23 : zone data 11681 basis 673 736=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z24 : zone data 11681 basis 737 800=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z25 : zone data 11681 basis 801 840=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11681x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 11681 1262467 1424470645384=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-799)) (u:=840) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-736)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-672)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-608)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-544)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-480)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-416)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-352)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-288)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-224)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-160)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-96)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-32)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤32
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤96
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤160
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤224
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤288
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤352
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤416
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤480
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤544
  · exact zone_clear z20 (by omega) h20
  by_cases h21 : n≤608
  · exact zone_clear z21 (by omega) h21
  by_cases h22 : n≤672
  · exact zone_clear z22 (by omega) h22
  by_cases h23 : n≤736
  · exact zone_clear z23 (by omega) h23
  by_cases h24 : n≤800
  · exact zone_clear z24 (by omega) h24
  exact zone_clear z25 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
