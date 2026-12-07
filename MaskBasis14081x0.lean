import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2427047,227754,1145917,47023,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x14,0x18,0x6,0xa]),
(7,#[0x1,0x71,0x2b,0x33,0x4d,0x55,0xf]),
(11,#[0x7ff,0x5a8,0x668,0x714,0x6c2,0xdc,0x3b0,0x436,0x28e,0x166,0x15a]),
(13,#[0x1fff,0x1402,0x884,0x418,0x212,0x920,0x1c0,0xe0,0x124,0x1210,0x608,0x844,0x100a]),
(17,#[0x1ffff,0x1ec37,0xaf3d,0x1f969,0x1277b,0x155bd,0x1bee1,0x6ecf,0x1974f,0x1cba7,0x1cdd9,0x1df7,0xf6ab,0x17b93,0x5a7f,0xf3d5,0x1b0df]),
(19,#[0x7ffff,0x5885e,0x2395c,0x556c8,0x191f8,0x6cc32,0x67262,0x25696,0x17d60,0x70f14,0x28f0e,0x6be8,0x696a4,0x464e6,0x4c336,0x1f898,0x136aa,0x3a9c4,0x7a11a]),
(23,#[0x7fffff,0x632f11,0x7d0b09,0x1314b7,0x6fa241,0x5f2a11,0x124f17,0x530733,0x2cba89,0x20f0ed,0x66ab09,0x2c90eb,0x570935,0x10d567,0x370f05,0x115d35,0x4ce0cb,0x68f249,0x854fb,0x245f7,0x6d28c9,0x10d0bf,0x8f4c7]),
(29,#[0x1,0x713d008,0x11a8086a,0x5b6284,0x84a3644,0x842f214,0x1404ca38,0x7a4090a,0x7149230,0x18682544,0x17048132,0x213621c,0x18c405c2,0x106c0d60,0xeb20c4,0x8c135c0,0x1ac0d82,0x10e808c6,0xe11b210,0x1320483a,0x8a90586,0x3124a38,0x14240978,0x714c80a,0xa13d084,0x89b1484,0x851b680,0x15840562,0x402f238]),
(31,#[0x7fffffff,0x638f8938,0x684b85ea,0x1792f684,0x689174ce,0x1ff4a206,0x573ec218,0x173ab254,0x3d90d256,0x68716de0,0x46aeaa34,0x1db13626,0x722e0be8,0x407e8b3c,0x472e1b98,0x28c965da,0x5ba69314,0x19d874e2,0x3cd17e02,0x17d0744e,0x646c8db8,0x2c557562,0x7b68e16,0x6a4b09bc,0x2a4d5ce8,0x18437cea,0x60452ff8,0x732e8916,0x216f49e8,0x57a1d216,0x1c91f1c6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14081 basis (-108) (-45)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14081 basis (-44) 19=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14081 basis 20 83=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14081 basis 84 147=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14081 basis 148 211=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14081 basis 212 275=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14081 basis 276 339=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14081 basis 340 403=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14081 basis 404 467=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14081 basis 468 531=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14081 basis 532 544=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14081x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 14081 1670899 2485301096164=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-108)) (u:=544) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-45)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤19
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤83
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤147
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤211
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤275
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤339
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤403
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤467
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤531
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
