import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1968903,578720,762583,368383,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x7f,0xe,0x54,0x4c,0x32,0x2a,0x70]),
(11,#[0x7ff,0x456,0x316,0x1ca,0x1b4,0x760,0x6e,0x2d8,0x538,0x68c,0x6a2]),
(13,#[0x1fff,0x1c6f,0x1ed5,0x6fd,0x1bb3,0x1d3d,0x15f3,0x13eb,0xf2f,0x1377,0xfd9,0xadf,0x1d8f]),
(17,#[0x1ffff,0xc78d,0x1685b,0x2fd1,0x9b65,0x18cc7,0x1532b,0xf03d,0x134b3,0x134b3,0xf03d,0x1532b,0x18cc7,0x9b65,0x2fd1,0x1685b,0xc78d]),
(19,#[0x7ffff,0x5586a,0x2366c,0x7c618,0x494f2,0x2e878,0x6ab42,0x3119e,0x25d26,0x13f90,0x9fc8,0x64ba4,0x7988c,0x42d56,0x1e174,0x4f292,0x1863e,0x366c4,0x561aa]),
(23,#[0x7fffff,0x72631a,0x2f096c,0x1b523a,0x49be50,0x5fa122,0x68f66,0x6306f4,0x74938a,0x8fa3c,0x23ae8c,0x293caa,0x553c94,0x3175c4,0x3c5f10,0x51c92e,0x2f60c6,0x66f160,0x4485fa,0xa7d92,0x5c4ad8,0x3690f4,0x58c64e]),
(29,#[0x1,0x1c7c73ef,0x1f85fed5,0x1fb4a7ed,0x1ffe519b,0x38dfdef,0xebf7cd3,0xd72eff5,0x1babebe5,0xfb7ce67,0x157b56df,0x1f4f1fd3,0x17f27bad,0x171bbd9f,0x16ddfd33,0x132feedb,0x1e6f763b,0xd7793fb,0x12fe3cbf,0x1edab7ab,0x199cfb7d,0x9f5f577,0xbfdd3ad,0x12cfbf5d,0x1defec71,0x16629fff,0xdf94b7f,0xadfe87f,0x1df38f8f]),
(31,#[0x1,0x5d7d0a4c,0x22e63af2,0x3ccf0656,0xd4cfd2c,0x5d07dcc4,0xab4b1be,0x49a9ee0e,0x55f324f0,0x4edf10d8,0x73f2503a,0x32f550dc,0x4589cf74,0x57cf1584,0x74d688d6,0x50ff4c64,0x2632ff0a,0x6b116b2e,0x21a8f3ea,0x2ef391a2,0x3b0aaf4c,0x5c0a4fce,0x1b08fb72,0xf24cfaa,0x70779592,0x7d8d2d50,0x233be0ba,0x34bf32b0,0x6a60f33c,0x4f5c6744,0x3250beba])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11969 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11969 basis (-447) (-384)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11969 basis (-383) (-320)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11969 basis (-319) (-256)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11969 basis (-255) (-192)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11969 basis (-191) (-128)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11969 basis (-127) (-64)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11969 basis (-63) 0=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11969 basis 1 64=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11969 basis 65 128=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11969 basis 129 192=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11969 basis 193 256=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11969 basis 257 320=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11969 basis 321 384=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11969 basis 385 448=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11969 basis 449 512=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11969 basis 513 576=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11969 basis 577 589=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11969x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 11969 1309443 1449977786342=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-447)) (u:=589) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-384)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-320)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-256)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-192)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-128)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-64)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤0
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤64
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤128
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤192
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤256
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤320
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤384
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤448
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤512
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤576
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
