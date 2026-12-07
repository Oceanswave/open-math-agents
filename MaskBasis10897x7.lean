import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4951690,510087,240427,202789,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x1a,0xe,0x1c,0x16]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x1,0x3f,0x555,0x25b,0x333,0x639,0x1c7,0x4cd,0x5a5,0x2ab,0x7c1]),
(13,#[0x1fff,0x1e6e,0x1ef4,0x6fe,0x1fb2,0x1d7c,0x15f6,0x1bea,0xfae,0x137e,0x1fd8,0xbde,0x1d9e]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0xdf83,0x54a2f,0x249bd,0x6265d,0x730ad,0x1c759,0x42dcb,0x691d3,0xf275,0x2e4f1,0x4b897,0x53b43,0x1ae39,0x350cf,0x3a647,0x3d925,0x7452b,0x41fb1]),
(23,#[0x1,0xf9a4e,0x44bad6,0x442f7c,0x64719e,0x61cee8,0x753558,0x3ee990,0x29617e,0x1597d2,0x7c56e0,0x52ccdc,0x3b334a,0x76a3e,0x4be9a8,0x7e8694,0x9977c,0x1aacae,0x177386,0x798e26,0x3ef422,0x6b5d22,0x7259f0]),
(29,#[0x1,0xd84645,0x10169a11,0x18042947,0x94409a3,0x10a13503,0xe411095,0x1037a21,0x249c485,0x7840459,0xd13200d,0xe21741,0x3a0c119,0x1610c303,0x154c0429,0x5080cab,0x1030c21b,0x620c171,0xba11c1,0xc01322d,0x6880879,0x848e491,0x117b021,0xa42209d,0x102b2143,0x116408a5,0x18a50807,0x2165a03,0x89886c1]),
(31,#[0x1,0x398a07fc,0xa97d5d8,0x4f7c96c0,0x5199d36a,0x4af9ce14,0x61be7aa0,0x16266f5a,0x730796c6,0x7cad6432,0x70dcab92,0x25c7a276,0x3d46cea8,0x65b10d7c,0x167d196c,0x7c0a78d6,0x6b1e503e,0x3698be68,0x3eb08da6,0x157362bc,0x6e45e3a4,0x49d53b0e,0x4c26b53e,0x6369e0ce,0x5af66468,0x55e7d86,0x28739f52,0x56cb998a,0x3693ef2,0x1babe950,0x3fe0519c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-522) (-459)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-458) (-395)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-394) (-331)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-330) (-267)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis (-266) (-203)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis (-202) (-139)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis (-138) (-75)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis (-74) (-11)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis (-10) 53=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10897 basis 54 117=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10897 basis 118 181=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10897 basis 182 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10897 basis 246 246=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x7 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 429429151890=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-522)) (u:=246) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-459)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-395)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-331)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-267)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-203)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-139)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-75)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-11)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤53
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤117
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤181
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤245
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
