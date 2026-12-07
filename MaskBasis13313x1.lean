import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2097088,1528855,943669,248935,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x1e,0x1e,0x1e,0x1e]),
(7,#[0x1,0x36,0x1e,0x6a,0x56,0x78,0x6c]),
(11,#[0x1,0x175,0x533,0xd7,0x725,0x789,0x11f,0x24f,0x6b1,0x4cb,0x2e9]),
(13,#[0x1fff,0xc7f,0x17d5,0x12fd,0x19bb,0x1cbd,0x1d73,0x13af,0xf4f,0x1767,0xfd3,0xafb,0x1f8d]),
(17,#[0x1,0x3fc5,0x152bb,0x124f7,0xcdc7,0x16e53,0xd71d,0x1d365,0x1783d,0xf07b,0x9b2f,0xe3ad,0x129db,0x18ecd,0x1bc93,0x1752b,0x8ff1]),
(19,#[0x7ffff,0x24d9c,0x1c35a,0x7a74,0x53b44,0x3b606,0x417b8,0x46a2e,0x730b8,0x6d152,0x4a8b6,0x1d0ce,0x74562,0x1de82,0x606dc,0x22dca,0x2e5e0,0x5ac38,0x39b24]),
(23,#[0x7fffff,0x2caed0,0x5cf188,0x671d90,0x23e0ea,0x7832d8,0x796b02,0x4e2b2a,0x85eec,0x3235a6,0x2ed14a,0x3441f6,0x6f822c,0x528b74,0x65ac4c,0x377a10,0x54d472,0x40d69e,0x1b4c1e,0x5707c4,0x9b8e6,0x118f3a,0xb7534]),
(29,#[0x1fffffff,0x1b2efef,0x145f7c77,0x965ee7f,0x1dd09fbd,0x1e27bcf3,0x165cb5df,0x9bd78fd,0xbdfcd53,0xa8df77b,0xff075af,0x1cfa3b3b,0xdb1dbd7,0x1d767793,0x174a7fd9,0x6ff94bb,0x127b9baf,0x1af6e36d,0x173717cf,0x1d6b83fd,0x17bbec55,0x12acfef5,0xfc7af65,0x1eeb4e9b,0x13cf791f,0xf7e42ef,0x1f9de9a5,0x1b8fbe8b,0x1dfdd361]),
(31,#[0x7fffffff,0x4d496137,0x34a32597,0x150b9d59,0xe31c91f,0xe160f6d,0x437311cb,0x7b0862b9,0x50e90b57,0x45575625,0xfd1679,0x47fd2881,0x210b7a4f,0x5c646c8d,0x3e8e45c1,0x699da245,0x2245b997,0x3a2717d,0x3136263b,0x725ed085,0x114bfe3,0x1e68bf01,0x246aeaa3,0x6ad0970b,0x1d4610df,0x5388cec3,0x36f06871,0x78938c71,0x1ab9d0a9,0x69a4c52d,0x6c8692b3])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13313 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13313 basis (-858) (-795)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13313 basis (-794) (-731)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13313 basis (-730) (-667)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13313 basis (-666) (-603)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13313 basis (-602) (-539)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13313 basis (-538) (-475)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13313 basis (-474) (-411)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13313 basis (-410) (-347)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13313 basis (-346) (-283)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13313 basis (-282) (-219)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13313 basis (-218) (-155)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13313 basis (-154) (-91)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13313 basis (-90) (-27)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13313 basis (-26) 37=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13313 basis 38 101=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13313 basis 102 165=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 13313 basis 166 229=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 13313 basis 230 293=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 13313 basis 294 357=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z19 : zone data 13313 basis 358 421=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z20 : zone data 13313 basis 422 485=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z21 : zone data 13313 basis 486 530=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13313x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13313 1536080 2337021424201=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-858)) (u:=530) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-795)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-731)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-667)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-603)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-539)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-475)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-411)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-347)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-283)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-219)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-155)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤(-91)
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤(-27)
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤37
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤101
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤165
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤229
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤293
  · exact zone_clear z17 (by omega) h17
  by_cases h18 : n≤357
  · exact zone_clear z18 (by omega) h18
  by_cases h19 : n≤421
  · exact zone_clear z19 (by omega) h19
  by_cases h20 : n≤485
  · exact zone_clear z20 (by omega) h20
  exact zone_clear z21 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
