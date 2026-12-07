import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2016835,869984,1230395,9153,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x1,0xeb,0x44f,0x699,0x257,0x13d,0x3c9,0x6a5,0x197,0x723,0x571]),
(13,#[0x1fff,0x700,0xa8,0x812,0x442,0x842,0x304,0x830,0x1084,0x1088,0x1204,0x540,0x38]),
(17,#[0x1,0x1752b,0x18ecd,0xe3ad,0xf07b,0x1d365,0x16e53,0x124f7,0x3fc5,0x8ff1,0x1bc93,0x129db,0x9b2f,0x1783d,0xd71d,0xcdc7,0x152bb]),
(19,#[0x1,0x366d1,0x4f383,0x43d17,0x74aa5,0x13b93,0x301bf,0x2aa79,0x6e619,0x3586b,0x561ad,0x18677,0x1e555,0x7d80d,0x49dc9,0x2552f,0x68bc3,0x41cf3,0xb66d]),
(23,#[0x7fffff,0x2d660e,0x1ca27c,0xb0bdc,0x6b5d8,0x68ac3a,0x45db50,0x764ac2,0x1179ca,0x241e76,0x7885cc,0x45cca6,0x6533a2,0x33a11e,0x6e7824,0x539e88,0x43526e,0xadba2,0x5c3516,0x1bad60,0x3bd0d0,0x3e4538,0x7066b4]),
(29,#[0x1fffffff,0x15ec2f7b,0xcdfb7c5,0x1f14df3b,0x797dabb,0x17b5c9bb,0x1bfd0dc7,0x18eb37f5,0x11ee4def,0xf93f29f,0x18eb6dcf,0x1fa49d7b,0xa7bfa9d,0xbdbf687,0xf17f739,0x73bfa3d,0x185bf6f5,0xe57f795,0x17ae497f,0x1cedb5c7,0x1e53f27d,0x1dec9de3,0xbfb35c7,0x18ec2ff7,0x1764eb7b,0x1756fa79,0x173eca3f,0x8fb7ecd,0x17bd0deb]),
(31,#[0x1,0x1917bd13,0x47d3032f,0x61da552d,0x202fa65f,0x399d2aa9,0x3913a6d9,0x3649b58d,0x4c1419ff,0x77108ef1,0xec6c6e3,0x342f3d0b,0x4e96534b,0xea7e57,0x4f3960d3,0x2eea8785,0x21e15775,0x4b069cf3,0x6a7e5701,0x52ca6973,0x50bcf42d,0x47636371,0xf7108ef,0x7f982833,0x31ad926d,0x1b65c89d,0x1554b99d,0x7a65f405,0x34aa5b87,0x74c0cbe3,0x48bde899])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13553 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13553 basis (-463) (-400)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13553 basis (-399) (-336)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13553 basis (-335) (-272)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13553 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13553 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13553 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13553 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13553 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13553 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13553 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13553 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13553 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13553 basis 305 368=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13553 basis 369 432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13553 basis 433 496=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13553 basis 497 560=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13553 basis 561 624=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13553 basis 625 655=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13553x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13553 1577804 83770974577=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-463)) (u:=655) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-400)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-336)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-272)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-208)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-144)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-80)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-16)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤48
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤112
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤176
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤240
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤304
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤368
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤432
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤496
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤560
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤624
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
