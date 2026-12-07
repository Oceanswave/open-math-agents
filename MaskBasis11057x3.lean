import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1715236,93207,751238,678575,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x1a,0xe,0x1c,0x16]),
(7,#[0x7f,0x43,0x25,0x19,0x19,0x25,0x43]),
(11,#[0x7ff,0x3e0,0x4aa,0x4b4,0x64c,0x18e,0x718,0x326,0x2d2,0x552,0x7c]),
(13,#[0x1,0x268,0x1460,0x226,0x1c80,0x1054,0x434,0xb08,0xa82,0x4e,0x1910,0x18a,0x590]),
(17,#[0x1ffff,0x1f2e9,0xfec3,0xcf37,0x7aaf,0xfb87,0x12d3f,0x1b55b,0x4ef7,0x1bdc9,0x16ab7,0x1f2d3,0x1877d,0x1d579,0x1b3cd,0x10dfd,0x5d3f]),
(19,#[0x7ffff,0x7a74,0x417b8,0x6d152,0x74562,0x22dca,0x39b24,0x1c35a,0x3b606,0x730b8,0x1d0ce,0x606dc,0x5ac38,0x24d9c,0x53b44,0x46a2e,0x4a8b6,0x1de82,0x2e5e0]),
(23,#[0x1,0x2daa65,0x4cb699,0x478d55,0x34e1cb,0x682ecd,0x713b91,0x5e7b01,0xb70ed,0x5415e7,0x7cd059,0x50c2f7,0x6f430b,0x1a0b3f,0x67a82b,0x370ed1,0xde7b,0x9dc8f,0x337417,0x53872d,0x2ab1e3,0x196d33,0x2655b5]),
(29,#[0x1,0x7ee377b,0x5bfb7e5,0x1b56dfab,0x59f7ebb,0x1ab5cbbf,0x1b7dcce7,0x1ca337ff,0x15de4fed,0xfe3e39f,0x1a676ddf,0x1fa1fd5b,0x1a78fe9f,0x3defec7,0xf97757d,0xfabba7d,0x18dfdef1,0x1e5fc797,0x16afe17f,0x1eedb997,0x1e71f1fd,0xdfc9eeb,0x1ffb314f,0x19ccefb7,0x1f74eb57,0x175fbe69,0x157edab7,0x9fb7f69,0x17bb1df9]),
(31,#[0x1,0x11cdc9b9,0x5243e5e3,0x5e2de95,0x7619740f,0x1b57a315,0x5176e919,0x522cb675,0x3f3802d7,0x48315cf7,0x468f233b,0x77a1b425,0x76432b69,0x68fa0b8d,0x671c1db1,0x29da7551,0xaae5b95,0xdb838e7,0x31d05f17,0x16d4c26f,0x242d85ef,0x5cc4f163,0x6f3a8c13,0x6b401cfd,0x2e6d344b,0x18976e8b,0x28c5ead9,0x702e986f,0x297b47a1,0x47a7c24b,0x1d93b389])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11057 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11057 basis (-91) (-28)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11057 basis (-27) 36=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11057 basis 37 100=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11057 basis 101 164=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11057 basis 165 228=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11057 basis 229 292=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11057 basis 293 356=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11057 basis 357 420=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11057 basis 421 484=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11057 basis 485 548=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11057 basis 549 612=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11057 basis 613 676=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11057 basis 677 736=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11057x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11057 1162668 571690749091=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-91)) (u:=736) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-28)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤36
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤100
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤164
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤228
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤292
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤356
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤420
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤484
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤548
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤612
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤676
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
