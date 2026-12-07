import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3699621,956311,546039,97538,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x1,0x3c9,0xeb,0x6a5,0x44f,0x197,0x699,0x723,0x257,0x571,0x13d]),
(13,#[0x1,0x48a,0xc6,0x318,0x1016,0xa24,0x168,0x5a0,0x914,0x1a02,0x630,0x18c0,0x1448]),
(17,#[0x1,0xe3b3,0x16f07,0x9db9,0x18a3f,0x49ef,0x165e9,0xb8eb,0xa577,0x1ba95,0x15c75,0x5e9b,0x1de49,0x1f147,0x76e5,0x183db,0x1371d]),
(19,#[0x7ffff,0x2b645,0x498b3,0x629c3,0x24d2d,0x41f89,0x3d08d,0xe571,0x1865b,0x5602f,0x7406b,0x5a619,0xea71,0x310bd,0x11f83,0x34b25,0x43947,0x4d193,0x226d5]),
(23,#[0x7fffff,0x1f6215,0x6ab39,0x95975,0x452dc9,0x790d0b,0x419733,0x564875,0x717249,0xcbc47,0x7b8245,0x61e0ad,0x350787,0x2241df,0x623d31,0x124e8f,0x2e126b,0x4ce983,0x50b09f,0x13b4a3,0x2e9a91,0x1cd561,0x2846f9]),
(29,#[0x1fffffff,0xfca7df2,0x17fbd724,0x11f6fd9a,0x19bfae3a,0x1eb85bf6,0x1d5be9e6,0x1c9bbbda,0xe5e2fee,0x7617fbe,0x1be77f14,0xea9efea,0x1ec9de3e,0xbdeebd8,0xfc75b6e,0x1db6b8fc,0x6f5def4,0x1f1ee4de,0x15fde55c,0xa3fb9f6,0x1f7fa1b8,0x1dfd1e9c,0x16f7764e,0x19e5f6ae,0x1bf6875e,0x171d7f66,0x166fdbe2,0x93af7fa,0x13ef94fc]),
(31,#[0x1,0x45572dca,0x2473726e,0x71b7071c,0x1d243e5e,0x5d8e82f8,0x2a178b7a,0x6f2da984,0x7f61974,0x7bd216c2,0x62a6d5e8,0x163b989e,0x48cd176e,0x304f79d4,0x6ceb48b2,0x1cfdd680,0x16bbf38,0x4d12d736,0x2b9ef20c,0x76e8b312,0x7919dc68,0x17ab6546,0x43684bde,0x2e986fe0,0x2195b4f6,0x5ed1e854,0x1f4171ba,0x7a7c24b8,0x38e0ed8e,0x764ece24,0x53b4eaa2])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-599) (-536)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-535) (-472)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-471) (-408)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-407) (-344)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-343) (-280)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-279) (-216)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis (-215) (-152)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis (-151) (-88)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis (-87) (-24)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis (-23) 40=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 41 104=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 105 168=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 169 232=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 233 296=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12833 basis 297 342=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x12 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 654209736790=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-599)) (u:=342) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-536)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-472)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-408)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-344)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-280)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-216)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-152)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-88)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-24)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤40
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤104
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤168
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤232
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤296
  · exact zone_clear z13 (by omega) h13
  exact zone_clear z14 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
