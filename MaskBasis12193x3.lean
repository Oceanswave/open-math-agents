import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5508509,742984,294357,257416,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x7,0x15,0xb,0x19]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x7ff,0x5a4,0x638,0x554,0x7c0,0x4cc,0x332,0x3e,0x2aa,0x1c6,0x25a]),
(13,#[0x1fff,0x1fb1,0xfab,0x1d97,0x6ef,0x1bcb,0xb9f,0x1e75,0x14f7,0x1dd9,0x1a6f,0x157d,0x37f]),
(17,#[0x1ffff,0x1685b,0x9b65,0x1532b,0x134b3,0xf03d,0x18cc7,0x2fd1,0xc78d,0xc78d,0x2fd1,0x18cc7,0xf03d,0x134b3,0x1532b,0x9b65,0x1685b]),
(19,#[0x1,0xc1fb,0x15f45,0x492bd,0x5323b,0x5a867,0x64d71,0x50e9d,0x625e5,0x393c5,0x23c9d,0x27a47,0x3970b,0xeb27,0x6615b,0x5c4cb,0x3d493,0x22fa9,0x5f831]),
(23,#[0x1,0x30cc7b,0x5a15e5,0x4ed689,0x33dc13,0x10a3f7,0x34e8e3,0x2833e7,0x5a0ba7,0x782bb1,0x7559d,0x352e53,0x4a74ad,0x39aae1,0xdd41f,0x65d05b,0x67cc15,0x47172d,0x6fc509,0x483bcd,0x116b73,0x27a85b,0x5e330d]),
(29,#[0x1,0x181b041a,0xa100b6c,0x14c8120e,0x2651c50,0x978a120,0x9868254,0x13629088,0x170b188,0x1c100bc8,0x609ae02,0x86a8d4,0x20e11b2,0x1085e428,0x928e062,0x1181c524,0x509e842,0x13621c10,0xac55840,0x101d6418,0x4f4020e,0x46343a0,0x44251b2,0xa905864,0x12147a4,0x28e2990,0x1c1204ca,0xdb40214,0x16083606]),
(31,#[0x1,0x4e7d4943,0x30e93aa7,0x358f281f,0xf44ec97,0x55061be7,0xe6281ff,0x4b998aad,0x54fa6135,0x6d317cd,0x2367543d,0x5eb45899,0x40a97d5d,0x5a4fbc81,0x60cec6d3,0x19f5846d,0x3621af99,0x4b637307,0x13df25b,0x3abe9503,0x191a2d7b,0x3c2ae6c5,0x33e8cb61,0x2c865f2b,0x355199d3,0x7f814671,0x67d860ab,0x693722f1,0x7814f1ad,0x655c970d,0x4292be73])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-543) (-480)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-479) (-416)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-415) (-352)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-351) (-288)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis (-287) (-224)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis (-223) (-160)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis (-159) (-96)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis (-95) (-32)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis (-31) 32=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12193 basis 33 96=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12193 basis 97 160=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12193 basis 161 215=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1164106415344=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-543)) (u:=215) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-480)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-416)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-352)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-288)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-224)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-160)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-96)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-32)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤32
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤96
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤160
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
