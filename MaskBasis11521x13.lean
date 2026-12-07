import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1286815,56704,1155295,750759,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1f,0x1,0x1,0x1,0x1]),
(7,#[0x7f,0x4a,0x64,0x1c,0x38,0x26,0x52]),
(11,#[0x1,0x25e,0x1d6,0x2ea,0x13e,0x732,0x4ce,0x7c8,0x574,0x6b8,0x7a4]),
(13,#[0x1,0x11ff,0x1d5f,0x1f6d,0x1bdd,0x17b7,0x1ef9,0x7df,0x1b7b,0xef7,0xdbf,0x1eaf,0x1fe3]),
(17,#[0x1,0x1fada,0xfbe6,0x15f3e,0x17eb6,0xfabe,0x18dfe,0x1bfd8,0xcfbe,0x1f7cc,0x6ff6,0x1fec6,0x1f57c,0x1b5fa,0x1f3ea,0x19f7c,0x16d7e]),
(19,#[0x7ffff,0x64e31,0x6870b,0x1f911,0x78847,0x272c3,0x12ba9,0x1326b,0x2b81d,0x254b3,0x4d2a5,0x381d5,0x564c9,0x15d49,0x434e5,0x6211f,0x89f9,0x50e17,0xc727]),
(23,#[0x7fffff,0x3cb581,0x1be08b,0x636983,0x2caed,0x2a7159,0x694a2d,0x44ae0f,0x445cf1,0x3b042f,0x9996b,0xe6137,0x6c8671,0x569991,0x7420dd,0xf3a23,0x707523,0x345297,0x1a8e55,0x375341,0x4196c7,0x5107d9,0x1ad3d]),
(29,#[0x1,0x37f7bc7,0x156dfabd,0x1b6e65fd,0x1dcce7db,0xcc53fff,0x1e39f7f1,0xf9a6ebf,0x1e9fd3c7,0x17e6f763,0x7d7d5dd,0x194b7f6f,0x1fb57f0b,0x1f56b977,0x16fe4f75,0xbbc9fdb,0x1ba75abf,0x143fab7f,0x1dbfb4a7,0xeeafaf9,0x11bbd9fb,0x18f2fe5f,0x1f5d967d,0x3fbe71f,0x1fff28cd,0x16f9ccef,0xfe99db7,0xf57edab,0x18f7bfb1]),
(31,#[0x1,0x55199d36,0x63730796,0x7543d46c,0x281f6b1e,0x2f1d26e4,0x7b32345a,0x1b49f790,0x1cc503fe,0x5257ce70,0xcbe56b2,0x35f32d88,0x2f9a1b4c,0x54ec3a4e,0x579f6182,0x6eafa540,0x2a5f576,0x4186f9ea,0x725c372a,0x32d859f4,0x11b4cfac,0x4d6a7d30,0xe73ea4a,0x7fc0a338,0x9ef92d8,0x5a2c4cde,0x2764b8f4,0x78d6f814,0x362bc2ae,0x69e0cec6,0x6cb998aa])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11521 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11521 basis (-49) 14=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11521 basis 15 78=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11521 basis 79 142=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11521 basis 143 206=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11521 basis 207 270=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11521 basis 271 334=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11521 basis 335 398=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11521 basis 399 462=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11521 basis 463 526=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11521 basis 527 590=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11521 basis 591 654=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11521 basis 655 718=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11521 basis 719 782=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 11521 basis 783 846=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 11521 basis 847 910=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 11521 basis 911 974=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 11521 basis 975 1001=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11521x13 : slope [16,3,5,7,11,13,17,19,23,29,31] 11521 1236617 402911296089=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-49)) (u:=1001) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤14
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤78
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤142
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤206
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤270
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤334
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤398
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤462
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤526
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤590
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤654
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤718
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤782
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤846
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤910
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤974
  · exact zone_clear z15 (by omega) h15
  exact zone_clear z16 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
