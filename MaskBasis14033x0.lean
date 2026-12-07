import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨50663763,1169884,53399,49625,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x7f,0x43,0x25,0x19,0x19,0x25,0x43]),
(11,#[0x7ff,0x361,0x4a3,0xb5,0x60d,0x18b,0x519,0x307,0x2d1,0x453,0x6d]),
(13,#[0x1fff,0x211,0x121,0x1003,0x409,0xc1,0x805,0x805,0xc1,0x409,0x1003,0x121,0x211]),
(17,#[0x1,0x51fe,0x15dd4,0x93de,0x1d9b8,0xa76e,0x171d6,0x1e9b2,0x1ede0,0x1ede,0x1365e,0x1ae3a,0x1db94,0x766e,0x1ef24,0xaeea,0x1fe28]),
(19,#[0x7ffff,0x4d8e2,0x25e2c,0x7c09c,0x4867a,0x76868,0x2eb50,0x11d9a,0x61d46,0x136d4,0x2b6c8,0x62b86,0x59b88,0xad74,0x1616e,0x5e612,0x3903e,0x347a4,0x471b2]),
(23,#[0x1,0x645adc,0x6c7172,0x3e3750,0x29b52e,0x74f682,0x1fb90a,0x2bcb68,0x1986de,0x779b2,0x3e60ae,0x7355c2,0x43aace,0x75067c,0x4d9ee0,0x7b6198,0x16d3d4,0x509df8,0x416f2e,0x74ad94,0xaec7c,0x4e8e36,0x3b5a26]),
(29,#[0x1fffffff,0xdb1dbd7,0x13cf791f,0x9bd78fd,0x1d6b83fd,0x145f7c77,0x174a7fd9,0x1f9de9a5,0xa8df77b,0x12acfef5,0x1dd09fbd,0x127b9baf,0x1dfdd361,0x1cfa3b3b,0x1eeb4e9b,0x165cb5df,0x173717cf,0x1b2efef,0x1d767793,0xf7e42ef,0xbdfcd53,0x17bbec55,0x965ee7f,0x6ff94bb,0x1b8fbe8b,0xff075af,0xfc7af65,0x1e27bcf3,0x1af6e36d]),
(31,#[0x1,0x60d4cfd2,0x7855f324,0x7ba4589c,0x7f852632,0x557a63b0,0x3bcac970,0x530799e6,0x2ebe8526,0x12e83ee6,0x36276f88,0x5612be78,0x5acbb588,0x293f3ae0,0x634b543e,0x3d719d12,0x48b98ebc,0x7c2ad2c6,0x75cfc94,0x11add35a,0x1e7d486a,0x11f6e46c,0x677c1748,0x64a17d74,0x6799e0ca,0xe9353dc,0xdc65eaa,0x4c64a1fe,0x391a25de,0x24cfaa1e,0x4bf32b06])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14033 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14033 basis (-561) (-498)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14033 basis (-497) (-434)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14033 basis (-433) (-370)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14033 basis (-369) (-306)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14033 basis (-305) (-242)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14033 basis (-241) (-178)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14033 basis (-177) (-114)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14033 basis (-113) (-50)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14033 basis (-49) 14=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14033 basis 15 25=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14033x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 14033 1662362 2184252974957=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-561)) (u:=25) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-498)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-434)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-370)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-306)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-242)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-178)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-114)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-50)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤14
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
