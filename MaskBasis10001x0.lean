import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨14429545,231293,68236,67817,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x7ff,0x28b,0xcd,0x629,0x5b,0x37,0x6c1,0x5a1,0x147,0x331,0x515]),
(13,#[0x1fff,0x11fd,0x1d5b,0x1f65,0x1bcd,0x1797,0x1eb9,0x75f,0x1a7b,0xcf7,0x9bf,0x16af,0xfe3]),
(17,#[0x1,0x16d7e,0x19f7c,0x1f3ea,0x1b5fa,0x1f57c,0x1fec6,0x6ff6,0x1f7cc,0xcfbe,0x1bfd8,0x18dfe,0xfabe,0x17eb6,0x15f3e,0xfbe6,0x1fada]),
(19,#[0x7ffff,0x32f50,0x5b18a,0x47d22,0x368e4,0x21b96,0x306ae,0x6a272,0xf698,0x3c83a,0x5c13c,0x196f0,0x4e456,0x7560c,0x69d84,0x2716c,0x44be2,0x518da,0xaf4c]),
(23,#[0x1,0x789dc8,0x7bd0c2,0x766e82,0x2adaa6,0x6f3d8,0x7e682c,0x2da70e,0x4cccb6,0x3b45b8,0x579ea,0x1e3556,0x6aac78,0x579ea0,0x1da2dc,0x6d3332,0x70e5b4,0x34167e,0x1bcf60,0x655b54,0x41766e,0x430bde,0x13b91e]),
(29,#[0x1,0x5584056,0x10889b14,0x1014714c,0x9470312,0x907532,0x1d0118d0,0x11826b80,0x20d81ac,0x70426c4,0x15130d04,0x2428f48,0xbc85108,0x16d8a100,0x1c4f4020,0x100bc8e,0x2146da,0x42284f4,0x4bc5090,0x82c322a,0x8d90838,0xd606c10,0x759062,0x2c6202e,0x132b8240,0x123038a4,0xca38a02,0xa364442,0x1a8086a8]),
(31,#[0x1,0x594ae27c,0x768635d8,0x1c5cdf50,0x2f39d168,0x4e93ed0c,0x53f533a0,0x75207e3a,0x59ab1ec2,0x6dcd5834,0x74f9825a,0x63dd2456,0x270fee22,0x4da5479c,0x3f760d44,0x711b6bc4,0x23d6d88e,0x22b06efc,0x39e2a5b2,0x4477f0e4,0x6a24bbc6,0x5a419f2e,0x2c1ab3b6,0x4378d59a,0x5c7e04ae,0x5ccafca,0x30b7c972,0x168b9cf4,0xafb3a38,0x1bac616e,0x3e47529a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10001 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10001 basis (-306) (-243)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10001 basis (-242) (-179)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10001 basis (-178) (-115)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10001 basis (-114) (-51)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10001 basis (-50) 13=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10001 basis 14 77=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10001 basis 78 90=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10001x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 10001 1000150 377201478284=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-306)) (u:=90) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-243)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-179)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-115)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-51)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤13
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤77
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
