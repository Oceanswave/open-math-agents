import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4071562,152993,629895,32731,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x1d,0x1b,0x17,0xf]),
(7,#[0x1,0x71,0x2b,0x33,0x4d,0x55,0xf]),
(11,#[0x1,0x674,0x792,0x1f2,0x3ac,0x74a,0x52e,0x35c,0x4f8,0x49e,0x2e6]),
(13,#[0x1fff,0x920,0x608,0x884,0xe0,0x100a,0x212,0x1210,0x1402,0x1c0,0x844,0x418,0x124]),
(17,#[0x1,0xfbe6,0x17eb6,0x18dfe,0xcfbe,0x6ff6,0x1f57c,0x1f3ea,0x16d7e,0x1fada,0x15f3e,0xfabe,0x1bfd8,0x1f7cc,0x1fec6,0x1b5fa,0x19f7c]),
(19,#[0x7ffff,0x6c62a,0x68e46,0x1ab98,0x6981e,0x4f2e0,0x569c8,0x134ec,0x2897c,0x57a6,0x65ea0,0x3e914,0x372c8,0x1396a,0x74f2,0x78196,0x19d58,0x62716,0x54636]),
(23,#[0x1,0x389bcc,0x4fd0d2,0x666e52,0x20fba6,0x42f7c8,0x7c392c,0x2ee70c,0x4d44be,0x1f15b8,0x3558ea,0x5a25d6,0x6ba45a,0x571aac,0x1da8f8,0x7d22b2,0x30e774,0x349c3e,0x13ef42,0x65df04,0x4a7666,0x4b0bf2,0x33d91c]),
(29,#[0x1fffffff,0x5989220,0x18e0e02,0x1811c884,0x5e02a4,0x12036114,0x1a40481a,0x5870160,0x4ceb0,0x4a92054,0x1c210138,0x6331048,0x1a608144,0x10688a82,0x8b14a8,0x54a3440,0x10544582,0x8a04196,0x4823318,0x720210e,0xa812548,0x35cc800,0x1a03868,0x16048096,0xa21b012,0x9501e80,0x844e206,0x101c1c60,0x1124668]),
(31,#[0x7fffffff,0x19a2f94c,0x57c39858,0x15c4fe6,0x636ab14a,0x69c1bf08,0x105776b4,0x26e0fc68,0x6d0b38cc,0x6da48c5c,0x6dd7a042,0x744d4536,0x1714673a,0xe994f16,0x5d78bc40,0x5b0a47b4,0x2de250da,0x23d1eba,0x68f29970,0x5ce628e8,0x6ca2b22e,0x4205ebb6,0x3a3125b6,0x331cd0b6,0x163f0764,0x2d6eea08,0x10fd8396,0x528d56c6,0x67f23a80,0x1a19c3ea,0x329f4598])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13697 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13697 basis (-78) (-15)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13697 basis (-14) 49=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13697 basis 50 113=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13697 basis 114 177=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13697 basis 178 241=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13697 basis 242 305=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13697 basis 306 324=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13697x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13697 1603017 1155803237224=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-78)) (u:=324) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-15)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤49
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤113
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤177
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤241
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤305
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
