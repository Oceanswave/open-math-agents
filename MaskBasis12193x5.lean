import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4311322,332407,394085,342041,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0x4c,0x70,0x54,0x2a,0xe,0x32]),
(11,#[0x1,0x1d6,0x13e,0x4ce,0x574,0x7a4,0x25e,0x2ea,0x732,0x7c8,0x6b8]),
(13,#[0x1,0xffc,0x17fa,0x1bf6,0x1dee,0x1ede,0x1f3e,0x1f3e,0x1ede,0x1dee,0x1bf6,0x17fa,0xffc]),
(17,#[0x1,0xff14,0x12bba,0x13de4,0x1c766,0x14edc,0x1d6b8,0x17a6c,0x1bc1e,0x1e0f6,0xd97a,0x75ae,0xedca,0x19b8e,0x9ef2,0x17752,0xa3fc]),
(19,#[0x1,0x271d6,0x1d3b4,0x6307e,0x56f30,0x12f2e,0x295f4,0x4cbb8,0x7278a,0x7b24a,0x524de,0x51e4e,0x1dd32,0x2fa94,0x74f48,0xcf6a,0x7e0c6,0x2dcb8,0x6b8e4]),
(23,#[0x7fffff,0x2d6037,0x8a73d,0xb994d,0x1585d9,0x382c2f,0x419ad3,0x545ae1,0x1373c1,0x442e67,0x5a845d,0x61ca27,0x645387,0x3a215b,0x667423,0x3cec9,0x75a2b,0x4b5983,0x74341d,0x1ba1a9,0x3299d1,0x3ce511,0x6c06b5]),
(29,#[0x1,0x10a51f00,0x9572088,0xf0808b2,0x608c8e8,0x1565080c,0x2e84704,0xe491424,0x10e05642,0x10b2d018,0x8c8a0d8,0x11a51026,0x1037a210,0x8035a26,0x3b08618,0x6184370,0x1916b004,0x2117b02,0x19022962,0x6c144c4,0x602d342,0x109a81c2,0x90a249c,0x83885d0,0xc0429aa,0x5c4c418,0x1344043c,0x4413aa4,0x3e2942]),
(31,#[0x7fffffff,0x5263e0ea,0x76087c4e,0x1076eb1a,0x3f7810d4,0x4687b13a,0x56452b6c,0x65bc1cb0,0xbaa7b90,0x29d05b1e,0x6529856e,0x6b38cc16,0x266d3472,0x2ac5e398,0x2972cfa0,0x1193f3a8,0x15cfc988,0x5f34e94,0x19c7a354,0x4e2cb664,0x68331cd6,0x76a194a6,0x78da0b94,0x9de55d0,0xd383da6,0x36d4a26a,0x5c8de162,0x2b081efc,0x58d76e08,0x723e106e,0x5707c64a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-243) (-180)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-179) (-116)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-115) (-52)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-51) 12=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis 13 76=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis 77 140=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis 141 204=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis 205 268=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12193 basis 269 288=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1750690840630=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-243)) (u:=288) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-180)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-116)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-52)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤12
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤76
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤140
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤204
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤268
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
