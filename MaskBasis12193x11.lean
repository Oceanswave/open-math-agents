import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨45346058,634167,39653,23049,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x1,0x3c,0x5a,0x66,0x66,0x5a,0x3c]),
(11,#[0x7ff,0x345,0xb3,0xe5,0x50d,0x583,0x41b,0x30b,0x271,0x4d1,0x22d]),
(13,#[0x1fff,0xfe3,0x16af,0x9bf,0xcf7,0x1a7b,0x75f,0x1eb9,0x1797,0x1bcd,0x1f65,0x1d5b,0x11fd]),
(17,#[0x1ffff,0x59cd,0x158f1,0x103d7,0xdda1,0xa657,0x1d117,0x1e331,0x16ca9,0x54db,0x331f,0x1a22f,0x1a995,0x16ed,0x1af03,0x3c6b,0xce69]),
(19,#[0x1,0x456da,0x65366,0x71b1c,0x79634,0x1f8aa,0x7a178,0x3bdc,0x6ad32,0x37760,0x6eec,0x4cb56,0x3bdc0,0x1e85e,0x551f8,0x2c69e,0x38d8e,0x66ca6,0x5b6a2]),
(23,#[0x1,0x2fca58,0x4cbbe0,0x4e1f34,0x65f48a,0x71aaca,0x75ad12,0x3e2b70,0x3862ee,0x10bdf2,0x6e52cc,0x31c4de,0x7b238c,0x334a76,0x4fbd08,0x77461c,0xed47c,0x48b5ae,0x53558e,0x512fa6,0x2cf872,0x7dd32,0x1a53f4]),
(29,#[0x1,0x4506c23,0x14d08c05,0x10a51f,0x8d28813,0x6a070a1,0x4110957,0x1081bd1,0x2428927,0x101164f,0x15a26401,0xe820e21,0xc1191d,0x1b086181,0x14d5301,0x32aca1,0x618437,0xe2620c1,0x11c105d,0x9916b,0x1c9a2021,0x19245091,0x2f60421,0x1aa42209,0x1438159,0x120452c5,0x1e294201,0x80c42cb,0x110d8289]),
(31,#[0x7fffffff,0x523c4b55,0x324d1bb1,0x3dc43847,0xb4d65a3,0x55115787,0xfe2b035,0x1391ce27,0x149b64a7,0x2cd05fd,0x33374217,0x7cd07059,0x45aaad19,0x4faf9801,0x525e8617,0x79630c69,0x1630c69f,0x68617a4b,0x19f5f3,0x18b555a3,0x1a0e0b3f,0x6842eccd,0x3fa0b341,0x6526d929,0x647389c9,0x2c0d47f1,0x61ea88ab,0x45a6b2d1,0x621c23bd,0xdd8b24d,0x2ad23c4b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12193 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12193 basis (-463) (-400)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12193 basis (-399) (-336)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12193 basis (-335) (-272)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12193 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12193 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12193 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12193 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12193 basis (-15) 28=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12193x11 : slope [16,3,5,7,11,13,17,19,23,29,31] 12193 1346374 1355394507720=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-463)) (u:=28) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-400)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-336)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-272)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-208)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-144)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-80)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-16)
  · exact zone_clear z6 (by omega) h6
  exact zone_clear z7 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
