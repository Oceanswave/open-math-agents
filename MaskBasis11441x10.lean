import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨4841015,378737,306615,35008,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x7f,0x19,0x43,0x25,0x25,0x43,0x19]),
(11,#[0x7ff,0x2cc,0xda,0x6e0,0x14e,0x516,0x68a,0x728,0x76,0x5b0,0x334]),
(13,#[0x1fff,0x17a7,0xcbf,0xd5f,0x7d7,0x1f63,0x13dd,0xef3,0x11bf,0x1af9,0x1ead,0x1f4d,0x197b]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x71d0c,0x3a07a,0x36e60,0xbdc4,0x2d61c,0x4b68a,0x67126,0x158ba,0x4ed12,0x48b72,0x5d1a8,0x648e6,0x516d2,0x386b4,0x23bd0,0x676c,0x5e05c,0x30b8e]),
(23,#[0x7fffff,0x5707c4,0x377a10,0x3441f6,0x4e2b2a,0x671d90,0xb7534,0x1b4c1e,0x65ac4c,0x2ed14a,0x796b02,0x5cf188,0x118f3a,0x40d69e,0x528b74,0x3235a6,0x7832d8,0x2caed0,0x9b8e6,0x54d472,0x6f822c,0x85eec,0x23e0ea]),
(29,#[0x1fffffff,0x11ee4def,0x185bf6f5,0x1764eb7b,0x1f14df3b,0x1fa49d7b,0x1cedb5c7,0x8fb7ecd,0x1bfd0dc7,0xf17f739,0xbfb35c7,0x15ec2f7b,0xf93f29f,0xe57f795,0x1756fa79,0x797dabb,0xa7bfa9d,0x1e53f27d,0x17bd0deb,0x18eb37f5,0x73bfa3d,0x18ec2ff7,0xcdfb7c5,0x18eb6dcf,0x17ae497f,0x173eca3f,0x17b5c9bb,0xbdbf687,0x1dec9de3]),
(31,#[0x1,0x193a4fb4,0x12d74f98,0x6d789c46,0x125de36a,0xb995f94,0x69f23a94,0x1685e73a,0x560d36e6,0x760d447e,0x11dfc392,0x75c7e04a,0x2dc6eb18,0x6fa81c5c,0x563d8566,0x6d2a3ce4,0x273c54b6,0x66a1bc6a,0x3a3815f6,0x18d763b4,0x5207e3ae,0x49c3fb88,0x7e22b06e,0x676cb06a,0x5ce7a168,0x295c4f96,0x29fa99d0,0x56c7ba48,0x62391eb6,0x19f2eb48,0x2df25c98])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis (-335) (-272)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis 241 271=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x10 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 744986040775=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-335)) (u:=271) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-272)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-208)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-144)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-80)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-16)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤48
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤112
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤176
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤240
  · exact zone_clear z8 (by omega) h8
  exact zone_clear z9 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
