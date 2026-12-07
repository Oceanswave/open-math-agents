import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4445940,624913,326417,291581,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x1,0x2d,0x59,0x47,0x63,0x1b,0x35]),
(11,#[0x7ff,0x295,0x199,0x463,0x169,0x607,0x607,0x169,0x463,0x199,0x295]),
(13,#[0x1fff,0x19cf,0x1a5f,0xfe9,0x1b75,0x73f,0x16eb,0x15db,0x1f39,0xbb7,0x5fd,0x1e97,0x1ce7]),
(17,#[0x1ffff,0x18be8,0x1f462,0x1ce92,0xbe8c,0xb9d2,0xe92e,0x973a,0x62fa,0x17d18,0x173a4,0x1d25c,0x12e74,0xc5f4,0x125ce,0x118be,0x5f46]),
(19,#[0x1,0x3839e,0x5e954,0x37ec,0x33b98,0x586b6,0x554f2,0x64ee4,0x5e1e8,0x68b66,0x66d16,0x1787a,0x27726,0x4f2aa,0x6d61a,0x19dcc,0x37ec0,0x2a97a,0x79c1c]),
(23,#[0x7fffff,0x249c57,0x583197,0x4635c9,0x23c11f,0x3066f1,0x31784b,0x8eba3,0x90bf5,0x3523a3,0x1e5529,0x764853,0x4a126f,0x14aa79,0x45c4ad,0x2fd091,0x45d711,0x521e8d,0xf660d,0x7883c5,0x13ac63,0x698c1b,0x6a3925]),
(29,#[0x1,0x1fb6bbc9,0xfef78e3,0xff74eb5,0x17eaf6ad,0x1d0feadf,0x12feedb9,0xdfda53f,0x1dbee673,0xafaf977,0x1ecc53ff,0x1b3f71bb,0x1c73efe3,0x197f1e5f,0x69bafdf,0x1efd7659,0x1e9e3fa7,0x11fdf38f,0x1763bf37,0x1ff28cdf,0x1ba7d7d5,0x1399df6f,0x1f296fed,0x76ddfd3,0x1ed5fc2f,0xd5bd5fb,0xb5cbbfd,0x11c7bdfd,0x4f75b7f]),
(31,#[0x1,0x2ff66580,0x1cbbea28,0x63b92d92,0x56e48eca,0x18ea1bda,0x2c5bcb86,0x6e97216c,0x627cf864,0x7722358e,0x3c5f9cc,0x4e0fd2aa,0x58e5629e,0x3a12dcf4,0x2ca9967a,0xd7c12be,0x7d483eb0,0x5e699534,0x2f3b485c,0x7946a71a,0x554bf072,0x339fa3c0,0x71ac44ee,0x261f3e46,0x3684e976,0x61d3da34,0x5bd85718,0x5371276a,0x49b49dc6,0x1457dd38,0x1a66ff4])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11777 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11777 basis (-507) (-444)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11777 basis (-443) (-380)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11777 basis (-379) (-316)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11777 basis (-315) (-252)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11777 basis (-251) (-188)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11777 basis (-187) (-124)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11777 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11777 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11777 basis 5 68=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11777 basis 69 132=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11777 basis 133 196=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11777 basis 197 260=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11777 basis 261 264=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11777x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11777 1278062 892166807454=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-507)) (u:=264) (by decide) (by decide)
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
  by_cases h8 : n≤68
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤132
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤196
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤260
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
