import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2317915,294357,742984,307621,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0xe,0x16,0x1a,0x1c]),
(7,#[0x1,0x59,0x63,0x35,0x2d,0x47,0x1b]),
(11,#[0x7ff,0x5a4,0x638,0x554,0x7c0,0x4cc,0x332,0x3e,0x2aa,0x1c6,0x25a]),
(13,#[0x1fff,0x1fc6,0x1abe,0xdfa,0xf76,0xf7a,0x17ce,0x1cfa,0x17bc,0x1bbc,0x17ec,0x1f56,0x18fe]),
(17,#[0x1ffff,0x16ed0,0xdb2a,0x17532,0x12ce6,0x1781e,0x18f8c,0xbf44,0xd63c,0xf1ac,0x8bf4,0xc7c6,0x1e07a,0x19cd2,0x132ba,0x1536c,0x2dda]),
(19,#[0x1,0x31bf0,0x5f528,0x6f524,0x32ee2,0x30ade,0x38eb2,0x70b72,0x4f48e,0x3a8f2,0x4f15c,0x712f2,0x4ed0e,0x4d71c,0x7b50c,0x4774c,0x24af6,0x14afa,0xfd8c]),
(23,#[0x1,0xdbc66,0x50b69e,0x45adcc,0x3641de,0x284efc,0x7172d8,0x5cf982,0xb7974,0x7507c6,0x5cd570,0x56ca74,0x2e536a,0xeab3a,0x63e0ae,0x2e9ed0,0x419f3a,0x1b4e8e,0x3f7214,0x7b826c,0x33b5a2,0x796d0a,0x663db0]),
(29,#[0x1,0x1ac106c,0x10a36d0,0x1204cae0,0x51c5320,0x1204851e,0x18645482,0x4a36444,0x118d0e80,0xe27a010,0x83101d6,0x15610158,0x1b10e084,0x4509e84,0x14923038,0x703124a,0x85e4288,0x841c236,0x6a021aa,0x1ae02304,0x201791c,0x5c2c62,0x889b148,0x104a8986,0x1e284812,0x1328e28,0x1d4c812,0x2db1420,0xd820d60]),
(31,#[0x1,0x7385257c,0x2e1b9572,0x53c6b7c0,0x49b9178e,0x5e7d860a,0x671ff028,0x333a6d54,0x2197cad6,0x59f465b0,0x62bc2ae6,0x2d7b3234,0x7d2a06ea,0x4f7c96c,0x1e5b1b98,0x7ccb621a,0x5846d33e,0x19d8da78,0x3693ef20,0x576054be,0x2c4cdeb4,0x67543d46,0xda62f9a,0x6b53e984,0x2ab65ccc,0x140ff8e6,0x5061be7a,0x71e89d92,0x3ed63ca,0x4ea9d874,0x3ea4a1ce])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-215) (-152)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-151) (-88)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-87) (-24)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-23) 40=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis 41 104=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis 105 168=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis 169 232=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis 233 296=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis 297 360=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12193 basis 361 424=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12193 basis 425 488=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12193 basis 489 543=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x12 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1213246049998=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-215)) (u:=543) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-152)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-88)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-24)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤40
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤104
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤168
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤232
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤296
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤360
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤424
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤488
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
