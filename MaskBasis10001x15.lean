import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4298449,68236,231293,89379,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0xa,0x6,0x18,0x14]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x7ff,0x15a,0x166,0x28e,0x436,0x3b0,0xdc,0x6c2,0x714,0x668,0x5a8]),
(13,#[0x1fff,0x1f1b,0xbed,0x1e9b,0x167b,0x9ef,0xbe7,0x19f5,0x1de5,0x179b,0x165f,0xdf5,0x163f]),
(17,#[0x1,0xb6bf,0x67df,0xbe7d,0x15b5f,0x1cfab,0x37fb,0x1d8df,0x199f7,0x1be67,0x1ec6f,0x17fb1,0x157cf,0x1eb6b,0xf9f5,0x1ef99,0x1f5b5]),
(19,#[0x7ffff,0x3057a,0x1b546,0x4be28,0x138b6,0x9a76,0x60cea,0x722b4,0x65bc,0x3cb82,0x41d3c,0x3da60,0x2d44e,0x57306,0x6e590,0x6d1c8,0x147d2,0x62ad8,0x5ea0c]),
(23,#[0x1,0x5c8f13,0x77a185,0x505d9b,0x2b6a99,0x760379,0x734167,0x72da7,0x4ccb69,0x38768b,0x2f3d41,0x2c78d5,0x2b1e35,0x2bcf5,0x516e1d,0x16d333,0x65b4e1,0x6682cf,0x1ec06f,0x1956d5,0x59ba0b,0x2185ef,0x48f13b]),
(29,#[0x1,0x11a8086a,0x84a3644,0x1404ca38,0x7149230,0x17048132,0x18c405c2,0xeb20c4,0x1ac0d82,0xe11b210,0x8a90586,0x14240978,0xa13d084,0x851b680,0x402f238,0x713d008,0x5b6284,0x842f214,0x7a4090a,0x18682544,0x213621c,0x106c0d60,0x8c135c0,0x10e808c6,0x1320483a,0x3124a38,0x714c80a,0x89b1484,0x15840562]),
(31,#[0x1,0x3e47529a,0x1bac616e,0xafb3a38,0x168b9cf4,0x30b7c972,0x5ccafca,0x5c7e04ae,0x4378d59a,0x2c1ab3b6,0x5a419f2e,0x6a24bbc6,0x4477f0e4,0x39e2a5b2,0x22b06efc,0x23d6d88e,0x711b6bc4,0x3f760d44,0x4da5479c,0x270fee22,0x63dd2456,0x74f9825a,0x6dcd5834,0x59ab1ec2,0x75207e3a,0x53f533a0,0x4e93ed0c,0x2f39d168,0x1c5cdf50,0x768635d8,0x594ae27c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis 166 229=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis 230 293=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis 294 306=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x15 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 112263614458=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-90)) (u:=306) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-27)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤37
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤101
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤165
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤229
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤293
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
