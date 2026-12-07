import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4492205,599616,206677,119851,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x699,0x3c9,0x723,0xeb,0x257,0x6a5,0x571,0x44f,0x13d,0x197]),
(13,#[0x1fff,0x1e9b,0xbe7,0x179b,0x163f,0xbed,0x9ef,0x1de5,0xdf5,0x1f1b,0x167b,0x19f5,0x165f]),
(17,#[0x1,0x15b5f,0x199f7,0x157cf,0x1f5b5,0xbe7d,0x1d8df,0x17fb1,0x1ef99,0x67df,0x37fb,0x1ec6f,0xf9f5,0xb6bf,0x1cfab,0x1be67,0x1eb6b]),
(19,#[0x1,0x41cf3,0x2552f,0x7d80d,0x18677,0x3586b,0x2aa79,0x13b93,0x43d17,0x366d1,0xb66d,0x68bc3,0x49dc9,0x1e555,0x561ad,0x6e619,0x301bf,0x74aa5,0x4f383]),
(23,#[0x1,0x36a7a2,0x1f6c8c,0x63c1ba,0x52ea78,0x6b3174,0x294fe4,0x423e9e,0x661de8,0x7a922e,0x299f1a,0xc6bba,0x5dd630,0x58f994,0x74495e,0x17b866,0x797c42,0x27f294,0x2e8cd6,0x1e574a,0x5d83c6,0x3136f8,0x45e56c]),
(29,#[0x1,0x884206f,0x60214d5,0x2848e49,0x1b05131,0x120884ab,0x7610c3,0x21e4d1,0x110b2d01,0xa070a13,0x8304647,0xd600991,0x100f8a5,0x510268d,0x1410710b,0x1423820b,0xc590229,0x947c021,0x26401ad,0x18988305,0x12143815,0x2d3423,0x2c9e101,0x10c21b81,0x15484413,0x3228361,0x49c4851,0xaca1019,0x1d810845]),
(31,#[0x7fffffff,0x50c2f497,0x7710e11d,0x507059f9,0x7e2b0351,0x24db2539,0x33417f41,0x754455e1,0x2aad198b,0x31649a37,0xc31a7cb,0x625aad23,0x1f5f3003,0x2cb462d3,0x3b337421,0x67139391,0x9c9c8e7,0x42eccdd,0x4b462d35,0x400cfaf9,0x44b55a47,0x53e58c31,0x6c59268d,0x5198b555,0x7aa22af,0x2fe82cd,0x1ca4db25,0xac0d47f,0x1f9a0e0b,0x388708ef,0x692f430b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-794) (-731)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-730) (-667)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis (-666) (-603)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis (-602) (-539)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis (-538) (-475)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis (-474) (-411)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis (-410) (-347)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10001 basis (-346) (-283)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10001 basis (-282) (-219)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10001 basis (-218) (-155)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10001 basis (-154) (-91)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10001 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10001 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10001 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10001 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10001 basis 166 229=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10001 basis 230 273=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 693652414155=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-794)) (u:=273) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-731)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-667)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-603)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-539)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-475)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-411)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-347)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-283)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-219)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-155)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-91)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-27)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤37
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤101
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤165
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤229
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
