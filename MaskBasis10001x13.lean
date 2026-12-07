import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1566590,206677,599616,294893,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x1,0x173,0x527,0x9f,0x635,0x3a9,0x15d,0x2c7,0x791,0x64b,0x4e9]),
(13,#[0x1fff,0x17ec,0x1cfa,0xf76,0x1fc6,0x1f56,0x17bc,0xf7a,0x1abe,0x18fe,0x1bbc,0x17ce,0xdfa]),
(17,#[0x1,0x1afd6,0x1f33e,0x17cfa,0x1afd6,0x17cfa,0xdfec,0xdfec,0x1f33e,0x1f33e,0xdfec,0xdfec,0x17cfa,0x1afd6,0x17cfa,0x1f33e,0x1afd6]),
(19,#[0x1,0x39e7,0x154bd,0x6c06f,0x6773,0x30d6d,0x29e55,0x5c993,0x51787,0x5a2d9,0x1b45b,0x61e8b,0x4993b,0x2a795,0x36b0d,0x4ee61,0x76037,0x3d2a9,0x679c1]),
(23,#[0x1,0x6c8bca,0x6df0c4,0x760f1a,0x28f2ba,0x66b2e8,0x7f2944,0x2f2f88,0xcc5ee,0x1257ba,0x2c7cca,0x185dd6,0x6bba18,0x533e34,0x5dea48,0x77a330,0x11f4f4,0x2294fe,0x174d66,0x5d4f14,0x58f06e,0x230fb6,0x53d136]),
(29,#[0x1,0x117b0210,0x80cab28,0x1c485124,0x64506c2,0x9d52110,0x1b818610,0x13c2022c,0xb4d08c,0x1590a1c0,0x60b8988,0x1006b44c,0xa3e010a,0x12c59022,0x82e8470,0x3885d04,0x110268d2,0x14201f14,0xc8b5802,0x4647418,0xe1426a,0xc42cb40,0xd1010f2,0x2186076,0x2212ae4,0x10d82898,0x922848e,0x5354c04,0x21037a2]),
(31,#[0x7fffffff,0xbd25e86,0x11dee21c,0x68382cfc,0x5606a3f8,0x29ca4db2,0x2cd05fd0,0x4455e1ea,0x662d5568,0x762c9346,0x18d3e58c,0x5a47896a,0x19f5f300,0x2d18b4d6,0x74217666,0x47389c9c,0x39391ce2,0x666e842e,0x6b2d18b4,0xcfaf98,0x5691e25a,0x31a7cb18,0x62c9346e,0x16aab466,0x5787aa22,0xbfa0b34,0x4db25394,0x1fc5606a,0x3f341c16,0x38477b88,0x617a4bd0])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-273) (-210)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-209) (-146)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis (-145) (-82)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis (-81) (-18)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis (-17) 46=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis 47 110=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis 111 174=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis 175 238=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10001 basis 239 302=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10001 basis 303 366=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10001 basis 367 430=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10001 basis 431 494=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10001 basis 495 558=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10001 basis 559 622=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10001 basis 623 686=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10001 basis 687 750=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10001 basis 751 794=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x13 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 428714550329=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-273)) (u:=794) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-210)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-146)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-82)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-18)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤46
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤110
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤174
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤238
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤302
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤366
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤430
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤494
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤558
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤622
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤686
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤750
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
