import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2502787,116006,1155293,1078543,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xa,0x6,0x18,0x14]),
(7,#[0x1,0x1b,0x47,0x2d,0x35,0x63,0x59]),
(11,#[0x1,0xfc,0x55a,0x6d2,0x366,0x71c,0x38e,0x66c,0x4b6,0x5aa,0x3f0]),
(13,#[0x1fff,0x1240,0x1820,0x422,0xe00,0x150,0x484,0x848,0x2a0,0x1c,0x1108,0x106,0x92]),
(17,#[0x1,0x1c766,0x1bc1e,0xedca,0xa3fc,0x13de4,0x17a6c,0x75ae,0x17752,0x12bba,0x1d6b8,0xd97a,0x9ef2,0xff14,0x14edc,0x1e0f6,0x19b8e]),
(19,#[0x1,0x48cfc,0x25d5a,0x5dac4,0x1936e,0x7dc42,0x67a38,0x17e16,0x53c74,0x745d4,0x2ba2e,0x2e3ca,0x687e8,0x1c5e6,0x423be,0x76c98,0x235ba,0x5aba4,0x3f312]),
(23,#[0x7fffff,0x2ed14a,0x9b8e6,0x4e2b2a,0x40d69e,0x23e0ea,0x65ac4c,0x2caed0,0x3441f6,0x118f3a,0x85eec,0x1b4c1e,0x7832d8,0x377a10,0x5cf188,0x6f822c,0xb7534,0x3235a6,0x5707c4,0x796b02,0x54d472,0x671d90,0x528b74]),
(29,#[0x1,0x14812147,0xc83101d,0x51c0c49,0x3820179,0x11404ca3,0xd81ac1,0xa416191,0x2b1561,0x12144217,0x1858c405,0xa640907,0x146da01,0x51b2221,0x1621c109,0x420e11b,0x1113629,0x16d8a1,0x18240995,0x808c687,0x1a108a13,0x1aa3501,0x261a095,0xd606c1,0x114c80a3,0x7a01071,0x48c0e29,0xe02304d,0x18a1204b]),
(31,#[0x1,0x7db91b08,0x2be78ac2,0x3f4b06a6,0x48cef82e,0x2d65dac4,0xabe649e,0xbeba64a,0x75c0a4fc,0x4e7ba458,0x59e67832,0x34b543ec,0x1498cbfc,0x53dc1d26,0x449eb8ce,0xaaf4c76,0x6e32f550,0x731d7922,0x64b83bca,0x3fd31928,0x37c2ad2c,0x4c1e679a,0x1a25de72,0x3f2503ae,0x5265d7d0,0x79267d50,0x235ba6b4,0x741f7312,0x6560d2fc,0x4351e7d4,0x10d89dbe])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14449 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14449 basis (-50) 13=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14449 basis 14 77=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14449 basis 78 141=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14449 basis 142 205=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14449 basis 206 269=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14449 basis 270 333=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14449 basis 334 397=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14449 basis 398 461=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14449 basis 462 507=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14449x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 14449 1736827 1575808878493=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-50)) (u:=507) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤13
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤77
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤141
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤205
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤269
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤333
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤397
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤461
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
