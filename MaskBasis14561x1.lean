import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨88363319,813441,34717,24038,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x12,0xc,0xc,0x12]),
(7,#[0x1,0x55,0x33,0x71,0xf,0x4d,0x2b]),
(11,#[0x7ff,0x5a2,0x62c,0x51c,0x6d0,0xec,0x370,0xb6,0x38a,0x346,0x45a]),
(13,#[0x1fff,0x1de6,0x1e9e,0xdfc,0xbf6,0x1f3a,0x17da,0x16fa,0x173e,0x1bf4,0xfec,0x1e5e,0x19ee]),
(17,#[0x1,0x1fc51,0xbba9,0x17927,0x166e3,0x1729d,0x18eb5,0x12f4d,0xde0f,0x1c1ed,0xcbd3,0xb5c7,0xe53b,0x11d9b,0x1927b,0x5775,0x28ff]),
(19,#[0x1,0x4dc0f,0x20a7f,0x34ad9,0x4955d,0x6f429,0x4f349,0x758f,0x31973,0x47715,0x28ee3,0x4e98d,0x71ae1,0x12cf3,0x142f7,0x3aa93,0x1b52d,0x7e505,0x703b3]),
(23,#[0x7fffff,0x76a056,0x2a399c,0x575168,0x49c95a,0x3d25e0,0x233e62,0x496ab4,0x6193e4,0x1ce326,0x1bf608,0x70783a,0x5c1e0e,0x106fd8,0x64c738,0x27c986,0x2d5692,0x467cc4,0x7a4bc,0x5a9392,0x168aea,0x399c54,0x6a056e]),
(29,#[0x1fffffff,0x1bd78fd4,0xa7fd9ba,0xfef5956,0x1361efee,0x1dfb2e5a,0x13ebb3bc,0x1bddf62a,0x1c7df45e,0x13de79f8,0xedebb6c,0x1fef5ae,0xd2fe77a,0x1ef7427e,0x1f3e8ece,0x1cdc5f3e,0x1f90bbde,0x17b9fd2c,0x1d6bdfe0,0xdb75edc,0x7e79ef2,0x1e8bef8e,0x151beef6,0xf7375f2,0x169d37ee,0x1dfde1b2,0x1aa6bdfc,0x1766ff94,0xafc7af6]),
(31,#[0x1,0x7a9135ac,0x2f99c652,0x736aa3e0,0x58be9386,0x266d8e9a,0x6e0f7c88,0x237f4558,0x6385cabc,0x1f74e512,0x487c69e6,0x2d7e832c,0x3df840ea,0x24d4dd6a,0x181b3bea,0x4ea3721e,0x784ec572,0x57dcd818,0x56bb2b24,0x57021fbc,0x34c17eb4,0x67963e12,0x48a72ef8,0x3d53a1c6,0x1aa2fec4,0x113ef076,0x5971b664,0x61c97d1a,0x7c556ce,0x4a6399f4,0x35ac895e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14561 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14561 basis (-349) (-286)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14561 basis (-285) (-222)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14561 basis (-221) (-158)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14561 basis (-157) (-94)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14561 basis (-93) (-30)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14561 basis (-29) 14=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14561x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 14561 1757060 828261834175=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-349)) (u:=14) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-286)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-222)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-158)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-94)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-30)
  · exact zone_clear z4 (by omega) h4
  exact zone_clear z5 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
