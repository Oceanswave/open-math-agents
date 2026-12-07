import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨13752757,790970,93713,35502,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x10,0x8,0x4,0x2]),
(7,#[0x7f,0x43,0x25,0x19,0x19,0x25,0x43]),
(11,#[0x1,0x473,0x707,0x19b,0x2b5,0x369,0x16d,0x2d5,0x599,0x60f,0x4e3]),
(13,#[0x1,0x813,0x305,0x1089,0x39,0xa9,0x843,0x1085,0x541,0x701,0x443,0x831,0x1205]),
(17,#[0x1,0x1f147,0x1ba95,0x49ef,0xe3b3,0x76e5,0x15c75,0x165e9,0x16f07,0x183db,0x5e9b,0xb8eb,0x9db9,0x1371d,0x1de49,0xa577,0x18a3f]),
(19,#[0x7ffff,0x27e44,0x492ba,0x66952,0x64d64,0x23f88,0x3938c,0xe17a,0x3961a,0x5703a,0x5c0ea,0x5869c,0x5e870,0x31c9c,0x11fc4,0x26b26,0x4a966,0x5d492,0x227e4]),
(23,#[0x7fffff,0x547338,0x27256a,0x19f312,0x193e4c,0x7ec106,0x783ae,0x639c64,0x56925a,0x49781e,0x2ba8b4,0x2b76a0,0x56ed4,0x2d15d4,0x781e92,0x5a496a,0x2639c6,0x75c1e0,0x60837e,0x327c98,0x48cf98,0x56a4e4,0x1cce2a]),
(29,#[0x1fffffff,0x11820383,0x80f4025,0xd604809,0x120006b9,0x19010871,0x12c8a041,0x8d100a9,0x8344541,0x906331,0xa481509,0x2c380b,0xc229203,0x472213,0x202cc49,0x48cd011,0x12113881,0x1012510d,0x14070d01,0x42a0495,0x3318241,0xa88b05,0x54022c5,0x8144d3,0x3842027,0x7580013,0x40481ad,0x900bc05,0x10701063]),
(31,#[0x7fffffff,0x7d059a0b,0x6be60067,0x1acb462d,0x288abc3d,0x3d25e861,0x129ca4db,0x96ab48f,0x4dd085d9,0x4c5aaad1,0x5ee21c23,0x30351fc5,0x4618d3e5,0x11ce2727,0x459268dd,0x2cfcd07,0x60b3f341,0x3b1649a3,0x64e47389,0x27cb1863,0x23f8ac0d,0x4438477b,0xb555a33,0x1ba10bb3,0x712d5691,0x5b253949,0x617a4bd,0x3c3d5115,0x3462d359,0x660067d7,0x5059a0bf])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10961 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10961 basis (-796) (-733)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10961 basis (-732) (-669)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10961 basis (-668) (-605)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10961 basis (-604) (-541)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10961 basis (-540) (-477)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10961 basis (-476) (-413)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10961 basis (-412) (-349)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10961 basis (-348) (-285)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10961 basis (-284) (-221)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10961 basis (-220) (-157)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10961 basis (-156) (-93)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10961 basis (-92) (-29)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10961 basis (-28) 35=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10961 basis 36 94=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10961x12 : slope [16,3,5,7,11,13,17,19,23,29,31] 10961 1147559 1016621319955=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-796)) (u:=94) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-733)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-669)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-605)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-541)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-477)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-413)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-349)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-285)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-221)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-157)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-93)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-29)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤35
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
