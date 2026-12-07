import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6845869,680056,266997,182180,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x1c,0x1a,0x16,0xe]),
(7,#[0x1,0x35,0x1b,0x63,0x47,0x59,0x2d]),
(11,#[0x1,0x257,0x197,0xeb,0x13d,0x723,0x44f,0x3c9,0x571,0x699,0x6a5]),
(13,#[0x1fff,0x139f,0x97f,0x1f4b,0x175d,0x7e7,0x1aed,0xdd7,0x19f9,0xebb,0x14bf,0x1fa5,0x1e73]),
(17,#[0x1ffff,0x78d6,0x5bb4,0x1117e,0x14db2,0x663e,0x195d4,0x1ebc0,0x1cd2c,0xd2ce,0xf5e,0xaea6,0x1f198,0x136ca,0x1fa22,0xb768,0x1ac78]),
(19,#[0x1,0x7d8c1,0x2fa29,0x76495,0x48ee9,0x76a19,0x2e393,0x21d3b,0x65c4b,0x13c57,0x6a3c9,0x523a7,0x5cb85,0x49c75,0x1856f,0x17713,0x2926f,0x145f5,0x31bf]),
(23,#[0x1,0x3e1e25,0x5eac13,0x2edf1,0x72a98d,0x61671d,0x515da9,0x6db17,0x6b48d9,0x6d94a3,0x3d0379,0x4662cf,0x734663,0x1ec0bd,0x4529b7,0x1b12d7,0x68db61,0x15ba8b,0x38e687,0x31954f,0xfb741,0x48357b,0x24787d]),
(29,#[0x1fffffff,0x1733bce7,0xdf87c3f,0x47fc4ff,0x17daaf55,0xf6666f7,0x1090ffff,0x7dc71df,0xcff9b33,0x127db36f,0x16bcf5b5,0x1edf692d,0x1d575d57,0x1d7d78f1,0x15abdbd5,0xaf6f56b,0x3c7afaf,0x1aaebaaf,0xd25bedf,0xb6bcf5b,0x1db36f93,0x13367fcd,0x1ee38ef9,0x1fffc243,0x1bd999bd,0xabd56fb,0x1fc8ff89,0x1f0f87ed,0x19cf733b]),
(31,#[0x7fffffff,0x6ac950b9,0x3988e5c3,0x162abab1,0x5e93d085,0x26768917,0x476c4d89,0x517e0279,0x73a8c21b,0xc71f127,0x48692b3d,0x4bb4a325,0x307b68e1,0x687485ab,0x22063fe9,0x2391705f,0x7a0e89c5,0x17fc6045,0x55a12e17,0x716de0d,0x24c52dd3,0x3cd49613,0x648f8e31,0x584315cf,0x1e407e8b,0x11b236e3,0x68916e65,0x210bc97b,0xd5d5469,0x43a7119d,0x1d0a9357])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12497 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12497 basis (-461) (-398)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12497 basis (-397) (-334)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12497 basis (-333) (-270)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12497 basis (-269) (-206)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12497 basis (-205) (-142)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12497 basis (-141) (-78)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12497 basis (-77) (-14)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12497 basis (-13) 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12497 basis 51 114=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12497 basis 115 178=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12497 basis 179 181=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12497x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12497 1397039 1176227323329=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-461)) (u:=181) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-398)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-334)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-270)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-206)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-142)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-78)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-14)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤50
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤114
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤178
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
