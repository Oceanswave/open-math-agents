import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3064853,282427,857797,243560,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x3,0x5,0x9,0x11]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x1,0x574,0x732,0x1d6,0x7a4,0x7c8,0x13e,0x25e,0x6b8,0x4ce,0x2ea]),
(13,#[0x1,0x1421,0xc81,0x415,0x283,0x1901,0x191,0x261,0x27,0x1051,0xa09,0x4d,0x10b]),
(17,#[0x1ffff,0x54db,0x59cd,0x331f,0x158f1,0x1a22f,0x103d7,0x1a995,0xdda1,0x16ed,0xa657,0x1af03,0x1d117,0x3c6b,0x1e331,0xce69,0x16ca9]),
(19,#[0x1,0x10fcd,0x5705b,0x44f65,0x233e5,0x39c95,0x7161b,0x66857,0x5d4b1,0x5c971,0xe93b,0xd2bb,0x6a167,0x5868f,0x2939d,0x27cc5,0x26f23,0x5a0eb,0x33f09]),
(23,#[0x7fffff,0x24f2a9,0xc64eb,0x6ba311,0x10f46d,0x68f047,0x2d8b89,0x62ba49,0x1214fb,0x531837,0x2890bf,0x347b3,0x4de2c1,0x7d0915,0x6c18cb,0x5f2849,0x125d47,0x11d1b5,0x620f17,0x362f09,0x8c5d7,0x572631,0x154f25]),
(29,#[0x1,0x1e902428,0xeb20c40,0x4928e06,0x2f23820,0x1328e280,0xd60836,0x1619152,0x562ac20,0x851085e,0x1c2c6202,0xea64090,0x428db4,0x110946c8,0x109b10e,0x1c236420,0x4d8a422,0xb6c5080,0x240995c,0x10118d0e,0x1e842284,0x10d51a8,0x12a261a0,0x1b041ac0,0x51c532,0x10713d0,0x181c5248,0x8c135c,0x509025e]),
(31,#[0x1,0x3f872447,0xeba903f,0x42df25c9,0x41a88fdd,0x58ed0c6b,0x2419f2eb,0x2c1a6dcd,0x6057d9d1,0x75b62391,0x22d0bce7,0x286f1ab3,0x5d2456c7,0x14d3e475,0x1cf152d9,0x54ce829f,0x7941732b,0x1b4a8f39,0x2e27cb29,0x636a24bb,0x4d58f615,0x673d0b45,0x9c46daf,0xb9bea07,0x33b65835,0x574f9825,0x5630b71b,0x3bf11583,0x13a4fb43,0x7c095d71,0x6224e1fd])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13921 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13921 basis (-138) (-75)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13921 basis (-74) (-11)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13921 basis (-10) 53=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13921 basis 54 117=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13921 basis 118 181=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13921 basis 182 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13921 basis 246 309=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13921 basis 310 373=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13921 basis 374 421=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13921x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13921 1642501 1542002676439=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-138)) (u:=421) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-75)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-11)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤53
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤117
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤181
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤245
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤309
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤373
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
