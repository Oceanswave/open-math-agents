import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨28619281,467993,45033,11000,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x7f,0x49,0x61,0x15,0x29,0x7,0x13]),
(11,#[0x7ff,0x368,0x4e2,0x2b4,0x60e,0x19a,0x598,0x706,0x2d4,0x472,0x16c]),
(13,#[0x1fff,0x1d7c,0x1fd8,0x1ef4,0x1bea,0x1d9e,0x1fb2,0x137e,0x1e6e,0x15f6,0xbde,0x6fe,0xfae]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x5c417,0x22b17,0x11cd9,0x5819d,0x47433,0x716b,0x27689,0x36951,0x65e05,0x207a7,0xa96d,0x116e5,0x568e1,0x4c2e3,0x3981b,0x1b389,0x68d45,0x6823b]),
(23,#[0x1,0x3e442f,0x1aac75,0xacbe9,0x529d99,0x21a53f,0x45dce1,0x245ad7,0x7349c3,0x6c8e33,0x1907dd,0x456e0f,0x7076a3,0x3be099,0x4c7137,0x4392cf,0x6b5a25,0x73ba3,0x7ca585,0x19b94b,0x17d351,0x2e3559,0x74227d]),
(29,#[0x1,0x684602d,0x14a204d1,0x212ae41,0x8927121,0x1200d689,0x4741823,0x214d53,0x17030c21,0x8470417,0x19344043,0xf604211,0x1c0ac85,0x50807c5,0x1051310d,0xc232283,0x8f80429,0x84d40e1,0x21081bd,0x10808b27,0x1a083885,0x10c303b,0x12aca101,0x11060b89,0x45ac013,0x1239245,0x9d5211,0x2c8114b,0xd018859]),
(31,#[0x7fffffff,0x50a93573,0x27119d87,0x554691ab,0x497b4217,0x665d122d,0x6323646d,0x33c80fd1,0x30862b9f,0x11f1c639,0x292c26f3,0x25ba6931,0x3c1a1c5b,0x42f5684b,0xa5ff181,0x3e83a271,0xe45c17d,0x18ffa51,0x5216af43,0x5a38583d,0xc965da5,0x4f643495,0x1c638f89,0x79d4610d,0xbf013cd,0x3626c4c7,0x3448ba67,0x6842de93,0x558962ab,0x61b988e5,0x4eac950b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-479) (-416)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-415) (-352)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-351) (-288)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-287) (-224)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis (-223) (-160)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis (-159) (-96)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis (-95) (-32)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis (-31) 32=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis 33 46=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x11 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 670153646884=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-479)) (u:=46) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-416)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-352)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-288)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-224)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-160)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-96)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-32)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤32
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
