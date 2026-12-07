import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1314806,358415,793751,762425,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x1,0x556,0x336,0x1ce,0x5b4,0x7e0,0x7e,0x2da,0x738,0x6cc,0x6aa]),
(13,#[0x1,0x27,0x415,0x4d,0x191,0x1421,0x1051,0x283,0x10b,0x261,0xc81,0xa09,0x1901]),
(17,#[0x1ffff,0x9b65,0x134b3,0x18cc7,0xc78d,0x2fd1,0xf03d,0x1532b,0x1685b,0x1685b,0x1532b,0xf03d,0x2fd1,0xc78d,0x18cc7,0x134b3,0x9b65]),
(19,#[0x1,0x54b4d,0x73259,0x54771,0x6b1e1,0x2ec95,0x73703,0x6505f,0x3dca1,0x59d31,0xcb9b,0x53bd,0x7a0a7,0x40ecf,0x29375,0x78d7,0xee2b,0x1a4cf,0x32d2b]),
(23,#[0x7fffff,0x2c6327,0xda43d,0xb895b,0x10a7d9,0x6a242f,0x419bc5,0x465ec1,0x1751c9,0x441e2f,0x388c5d,0x494aa7,0x655293,0x3a311d,0x747823,0x138ae9,0x37a63,0x23d983,0x742457,0x1be509,0x5a91d1,0x3c25b1,0x64c635]),
(29,#[0x1,0x19141b08,0xb4d08c0,0xf804294,0x268d288,0x509a81c,0x12ae4110,0xde88420,0x1124e242,0x8b27840,0x4c8035a,0x10710ba,0x182323a0,0x18430c0e,0x29aa602,0x10195650,0x1c0c3086,0x1713106,0x17423820,0x16b004c8,0x879344,0x1091c922,0x10845ec,0x2209d52,0xe056428,0x452c590,0xa50807c,0xc42cb4,0x4360a26]),
(31,#[0x1,0x496c963b,0x61962de5,0x5c88d63b,0x2c53d639,0x3e1af825,0x73b485c5,0x51e0339f,0x59b4274b,0x5c49daa9,0x5fe80699,0x3977d45,0x6a1bda31,0x432627cf,0x2707e955,0x2659e965,0x26979a65,0x2a97e0e5,0x73e464c3,0xc5bd857,0x22bee9c1,0x196017fb,0x155b923b,0x52e42d9b,0x79cc078b,0x23a12dcf,0x241f587d,0x1c6bca35,0x5c6b113b,0x27b46987,0x5c693693])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-360) (-297)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-296) (-233)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-232) (-169)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-168) (-105)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-104) (-41)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-40) 23=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis 24 87=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis 88 151=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis 152 215=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis 216 279=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis 280 343=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis 344 407=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis 408 471=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 472 535=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10961 basis 536 599=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10961 basis 600 663=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10961 basis 664 727=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10961 basis 728 791=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10961 basis 792 799=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 295403436508=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-360)) (u:=799) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-297)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-233)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-169)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-105)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-41)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤23
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤87
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤151
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤215
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤279
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤343
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤407
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤471
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤535
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤599
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤663
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤727
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤791
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
