import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4271157,1007438,539151,22709,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x12,0xc,0xc,0x12]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x1,0x4cd,0x25b,0x7c1,0x1c7,0x555,0x2ab,0x639,0x3f,0x5a5,0x333]),
(13,#[0x1fff,0x1c0,0x100a,0x920,0x844,0x212,0x608,0x418,0x1210,0x884,0x124,0x1402,0xe0]),
(17,#[0x1,0x17ccf,0xdafd,0x1637f,0x7df3,0x1f637,0x19f57,0x1e7d5,0x15fad,0xd7eb,0xaf9f,0x1abe7,0x1b1bf,0x13ef9,0x1fb1b,0xfd6d,0x1ccfb]),
(19,#[0x1,0x5ee5,0x4563b,0x6c955,0x60767,0x33cc9,0x39b19,0x1695b,0x79417,0x570f1,0xf0eb,0x6829f,0x5a969,0x18d9d,0x133cd,0x66e07,0x2a937,0x5c6a3,0x277a1]),
(23,#[0x7fffff,0x62370e,0x3d085e,0x1322fa,0x4ab354,0x4fe430,0x65f4c,0x63c692,0x25999a,0x25d23c,0x30afa8,0x4e1caa,0x553872,0x15f50c,0x3c4ba4,0x5999a4,0x4963c6,0x32fa60,0xc27f2,0x2acd52,0x5f44c8,0x7a10bc,0x70ec46]),
(29,#[0x1fffffff,0x210e39,0x542549,0x8089233,0x41198c1,0x6758001,0x3040707,0x12281065,0x1c0580b,0x18819089,0xa0a88b,0x14809035,0x3d0095,0x88054a3,0x9203611,0x21b0125,0x114a8045,0xa402f01,0xb02404b,0x14454141,0x4426047,0x140680e1,0x9820513,0x18380831,0x6b99,0xc66209,0x13124405,0x4a90a81,0x71c2101]),
(31,#[0x1,0x73960d39,0x2a5b8769,0x73d0b685,0x489d36cb,0x1ff98283,0x6f1ee211,0x1733a555,0x2594d2e7,0x7a6065f1,0x42aeea87,0x3d13322f,0x7cae03a9,0xbe997d,0x463b1b1b,0x2c6b649b,0x5926d635,0x58d8dc63,0x3e997d01,0x15c0753f,0x744cc8bd,0x61577543,0xfa6065f,0x674b29a5,0x2aa5cce9,0x84778f7,0x41419ff9,0x536cb913,0x216d0bcf,0x16e1da55,0x1cb069cf])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13249 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13249 basis (-574) (-511)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13249 basis (-510) (-447)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13249 basis (-446) (-383)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13249 basis (-382) (-319)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13249 basis (-318) (-255)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13249 basis (-254) (-191)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13249 basis (-190) (-127)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13249 basis (-126) (-63)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13249 basis (-62) 1=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13249 basis 2 65=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13249 basis 66 129=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13249 basis 130 193=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13249 basis 194 257=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13249 basis 258 307=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13249x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 13249 1525016 65031686062=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-574)) (u:=307) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-511)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-447)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-383)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-319)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-255)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-191)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-127)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-63)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤1
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤65
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤129
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤193
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤257
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
