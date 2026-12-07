import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨6729548,985543,307187,287979,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x7f,0x13,0x7,0x29,0x15,0x61,0x49]),
(11,#[0x1,0x4f8,0x74a,0x792,0x2e6,0x35c,0x3ac,0x674,0x49e,0x52e,0x1f2]),
(13,#[0x1,0x606,0xb4,0x5a,0x512,0xc60,0x1144,0x8a2,0x18c,0x1228,0x1680,0xb40,0x1818]),
(17,#[0x1ffff,0x1bfb0,0x1e7aa,0x1fcb4,0x1ee4e,0x15bda,0xefb8,0x19e6e,0xba7e,0x1f974,0x1d9e6,0x77dc,0x16f6a,0x1c9de,0xb4fe,0x1579e,0x37f6]),
(19,#[0x1,0x7a11d,0x3a9d1,0x136e3,0x1f989,0x4c717,0x474a7,0x6d625,0x16ae9,0x68d0f,0x70b17,0x17569,0x246b7,0x652e3,0x68e33,0x119f9,0x476c9,0xb95d,0x3885f]),
(23,#[0x1,0x459f19,0x7523c3,0x503797,0x2f720d,0x76ca51,0x37411f,0x33ad23,0xcaa7b,0x3170db,0x6e39a1,0x2ed4d1,0xb2b75,0x59c77,0x5b0e8d,0x5e5531,0x44b5cd,0x7882ed,0xa536f,0x304ef5,0x69ec0b,0x43c4af,0x18f9a3]),
(29,#[0x1fffffff,0xfb57679,0x17be3dc9,0xa9efea7,0xdfb7ae1,0x127df29f,0x17764eb7,0x17a1bd77,0x17cefe29,0x1ae3acdf,0x1d24ebdf,0x1fa3d39d,0x18fcedb5,0x11d85fef,0xdfb351f,0x1e2b37ed,0x1dfe86e3,0xb6dcfc7,0xe72f17f,0x1ef5c92f,0x1ecd71d7,0x51fdcfb,0x1baf617b,0x1b5c9bbb,0x1e53ef93,0x1d7b7ed,0x195fde55,0x4ef1f7b,0x79bab7d]),
(31,#[0x7fffffff,0x59d83079,0x2782b7c1,0x344c97b1,0x4d3fd009,0x6e53888d,0x4b3565a1,0x71612e59,0x71a20aeb,0x4fe1d031,0x68e8625b,0x239d213d,0x349b4e23,0x40b5558f,0x2e563943,0x323b6255,0x2a46dc4d,0x429c6a75,0x71aaad03,0x4472d92d,0x3c84b9c5,0x5a461717,0xc0b87f3,0x5750458f,0x1a74868f,0x5a6acd3,0x3111ca77,0x100bfcb3,0xde9322d,0x3ed41e5,0x1e0c1b9b])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13297 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13297 basis (-555) (-492)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13297 basis (-491) (-428)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13297 basis (-427) (-364)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13297 basis (-363) (-300)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13297 basis (-299) (-236)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13297 basis (-235) (-172)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13297 basis (-171) (-108)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13297 basis (-107) (-44)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13297 basis (-43) 20=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13297 basis 21 84=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13297 basis 85 148=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13297 basis 149 173=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13297x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13297 1533311 366830639259=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-555)) (u:=173) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-492)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-428)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-364)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-300)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-236)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-172)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-108)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-44)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤20
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤84
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤148
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
