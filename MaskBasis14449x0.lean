import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨25339696,1155293,116006,66661,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0xa,0x6,0x18,0x14]),
(7,#[0x1,0x59,0x63,0x35,0x2d,0x47,0x1b]),
(11,#[0x1,0x7e0,0x6aa,0x5b4,0x6cc,0x1ce,0x738,0x336,0x2da,0x556,0x7e]),
(13,#[0x1fff,0x1240,0x1820,0x422,0xe00,0x150,0x484,0x848,0x2a0,0x1c,0x1108,0x106,0x92]),
(17,#[0x1,0x1d9b8,0x1ede0,0x1db94,0x1fe28,0x93de,0x1e9b2,0x1ae3a,0xaeea,0x15dd4,0x171d6,0x1365e,0x1ef24,0x51fe,0xa76e,0x1ede,0x766e]),
(19,#[0x1,0x4fcc4,0x25aba,0x748d6,0x4c76c,0x77d08,0x2f31c,0xfd1a,0x71e52,0x5745c,0x3a2ea,0x4a78e,0x58bf0,0x38cf4,0x10bee,0x36e32,0x6b12e,0x5d5a4,0x233f2]),
(23,#[0x7fffff,0x4a2dd2,0x71d90c,0x351caa,0x6b02f2,0x1f12b8,0x5a6646,0x4d05ba,0x2cdf04,0x22e78c,0x6ef42,0x3c196c,0x36983c,0x42f760,0x31e744,0x20fb34,0x5da0b2,0x62665a,0x1d48f8,0x4f40d6,0x5538ac,0x309b8e,0x4bb452]),
(29,#[0x1,0x1204bc5,0x104d7011,0x9246071,0x1d008389,0x4051c53,0x16083581,0x8986825,0xa8d4043,0x284f421,0x1d0118d,0x1048132b,0xdb14201,0xc521113,0x16420e11,0x21c109b,0x1222128d,0x10a36d,0x15320483,0xc6202e1,0x10bc851,0x1080ac55,0x9058645,0x6b041b,0x128e2809,0x470402f,0x3818925,0x203ac83,0x8f48121]),
(31,#[0x1,0x6276f886,0x7d486a3c,0x32b0697e,0x3ee625d0,0x35a235ba,0x1e499f54,0x65d7d0a4,0xeb9f928,0x2344bbce,0xf33cd4c,0x5a58df0a,0x43fd3192,0x2e0ef2b2,0x7922e63a,0x437197aa,0x55e98ec2,0x5c67449e,0x4d4f7074,0x498cbfc2,0x50fb1a5a,0x32b3ccf0,0x73dd22c4,0x149f9d70,0x250beba6,0x2af99278,0x5dac45ac,0xba4677c,0x7e960d4c,0x3c5612be,0x611f6e46])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14449 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14449 basis (-507) (-444)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14449 basis (-443) (-380)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14449 basis (-379) (-316)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14449 basis (-315) (-252)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14449 basis (-251) (-188)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14449 basis (-187) (-124)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14449 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14449 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14449 basis 5 50=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14449x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 14449 1736827 673310353075=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-507)) (u:=50) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-444)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-380)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-316)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-252)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-188)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-124)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-60)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤4
  · exact zone_clear z7 (by omega) h7
  exact zone_clear z8 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
