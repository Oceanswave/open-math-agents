import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2345163,824672,477427,211376,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x1,0x4f8,0x74a,0x792,0x2e6,0x35c,0x3ac,0x674,0x49e,0x52e,0x1f2]),
(13,#[0x1fff,0xbed,0x167b,0xbe7,0x1de5,0x165f,0x163f,0x1f1b,0x1e9b,0x9ef,0x19f5,0x179b,0xdf5]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x564e3,0x27687,0x58c1f,0x4c2b7,0x17971,0x2295f,0x3b899,0x64f15,0x15ec9,0x137a9,0x28f27,0x191dd,0x7a945,0xe9e9,0x6d433,0x7831b,0x616e5,0x4726b]),
(23,#[0x7fffff,0x25d23c,0xc27f2,0x4ab354,0x15f50c,0x70ec46,0x25999a,0x32fa60,0x1322fa,0x553872,0x7a10bc,0x63c692,0x4963c6,0x3d085e,0x4e1caa,0x5f44c8,0x65f4c,0x5999a4,0x62370e,0x30afa8,0x2acd52,0x4fe430,0x3c4ba4]),
(29,#[0x1fffffff,0x14105861,0x19c01c01,0x414a095,0xb5a8001,0x7007007,0x4804993,0x5482941,0x2288a23,0x2311445,0x15a80015,0x6070321,0x10c34105,0x18190981,0x4c99201,0x1264c9,0x642607,0x820b0c3,0x1303819,0xa00056b,0x88a2311,0x11144511,0xa504a9,0x12648049,0x18038039,0x56b5,0xa414a09,0xe00e7,0x186820b]),
(31,#[0x1,0x342f39d1,0xf6159ab,0x7f71127,0x11eb6c47,0x71b5125d,0x12bae3f,0x3ece8e05,0x1652b89f,0x2193a4fb,0x2b069b73,0x34a8f393,0x44560ddf,0x72eb4833,0x4afca0b9,0x3ac616e3,0x4768635d,0x1d053f53,0x4c12d74f,0x7bb06a23,0x49cf152d,0x4ed960d5,0x5f25c985,0x791d4a69,0x2071737d,0x7c75d481,0x3a48ad8f,0x6236d789,0x6488efe1,0x559a86f1,0xb9cf42d])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-844) (-781)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-780) (-717)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-716) (-653)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-652) (-589)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis (-588) (-525)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis (-524) (-461)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis (-460) (-397)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis (-396) (-333)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis (-332) (-269)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10897 basis (-268) (-205)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10897 basis (-204) (-141)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10897 basis (-140) (-77)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10897 basis (-76) (-13)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10897 basis (-12) 51=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10897 basis 52 115=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10897 basis 116 179=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10897 basis 180 243=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10897 basis 244 307=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10897 basis 308 371=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 10897 basis 372 435=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 10897 basis 436 489=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x9 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 246106814631=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-844)) (u:=489) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-781)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-717)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-653)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-589)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-525)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-461)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-397)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-333)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-269)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-205)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-141)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-77)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-13)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤51
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤115
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤179
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤243
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤307
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤371
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤435
  · exact zone_clear z19 (by omega) h19
  exact zone_clear z20 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
