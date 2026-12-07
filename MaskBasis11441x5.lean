import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3714388,306615,378737,296171,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x8,0x2,0x10,0x4]),
(7,#[0x7f,0x64,0x38,0x52,0x4a,0x1c,0x26]),
(11,#[0x7ff,0x19a,0x16c,0x60e,0x472,0x2b4,0x2d4,0x4e2,0x706,0x368,0x598]),
(13,#[0x1fff,0x12f7,0x1d37,0x156f,0xf9d,0x17f1,0x1cdd,0xecf,0x3fb,0xe7d,0x1dab,0x1b2f,0x1bd3]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x5c730,0x72f02,0x19db0,0x7a08e,0x470d6,0x16d2a,0x73648,0x2e8d4,0x2dca4,0x253b4,0x2b174,0x126ce,0x54b68,0x6b0e2,0x7105e,0xdb98,0x40f4e,0xce3a]),
(23,#[0x7fffff,0x7523e,0x42f76,0x8b37c,0x55351c,0x71cc26,0x595da,0x32d8f0,0x33235a,0x45ba52,0x7a06b4,0x63ce88,0x1173c6,0x2d605e,0x4a5da2,0x5ac4cc,0xf1b4c,0x5ba9a0,0x64338e,0x38acaa,0x3ecd10,0x6ef420,0x7c4ae0]),
(29,#[0x1fffffff,0x1bc7dec9,0x1b7ed0eb,0xeef6b93,0x1b28fee7,0x1deb925f,0x16e7e3ad,0x6fdbe2b,0x1f7c7617,0x1bfa3d39,0xb8eb37f,0x1bd77bd,0x1ca7e4fb,0xa754f7f,0x5f6aecf,0x1cdd5be9,0x1fbcab95,0x17c9f94f,0xf7baf61,0x1fb35c75,0x72f17f7,0x1a1b8fbf,0x151f6fd9,0xd71f9db,0x1e9275ef,0x19dfc537,0x1275bddd,0x15c2dfb7,0x4def8f7]),
(31,#[0x1,0x64c2df25,0x7975a419,0x5b11c8f5,0x6e922b63,0x27ea6741,0x72ca5713,0x4f42d173,0x2ced960d,0x306efc45,0x1c3fb889,0x575207e3,0x3b1da18d,0x1d1c0afb,0x71ab350d,0x4f152d93,0x49b4a8f3,0x30acd58f,0x5f5038b9,0x3185b8dd,0x47e04aeb,0x111dfc39,0x223f760d,0x3069b735,0x4e8b42f3,0x48ea534f,0x2e657e5,0x46d44977,0x2f1388db,0x1825ae9f,0x24fb4327])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis 305 335=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 1003632990656=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-271)) (u:=335) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-208)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-144)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-80)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-16)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤48
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤112
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤176
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤240
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤304
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
