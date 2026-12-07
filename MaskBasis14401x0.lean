import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3965754,725363,735424,96635,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x5,0x3]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x1,0x47,0x35,0x59,0x1b,0x2d,0x63]),
(11,#[0x1,0x35c,0x1f2,0x2e6,0x52e,0x792,0x49e,0x74a,0x674,0x4f8,0x3ac]),
(13,#[0x1fff,0x1a7b,0x1f65,0x16af,0x1eb9,0x11fd,0xcf7,0x1bcd,0xfe3,0x75f,0x1d5b,0x9bf,0x1797]),
(17,#[0x1,0x3fc5,0x152bb,0x124f7,0xcdc7,0x16e53,0xd71d,0x1d365,0x1783d,0xf07b,0x9b2f,0xe3ad,0x129db,0x18ecd,0x1bc93,0x1752b,0x8ff1]),
(19,#[0x1,0x6996a,0x39c6c,0x7e2a8,0xbc7a,0x6ca6c,0x6eec0,0x515b6,0x1dee,0x1a796,0x69e58,0x77b80,0x6da8a,0x3776,0x36536,0x5e3d0,0x1547e,0x3639c,0x56996]),
(23,#[0x1,0x4a585f,0x609977,0x1c3e69,0x691597,0x15c6ab,0x56b44b,0x2dc1f1,0x39c317,0x5ef91,0x1666e5,0x731c4d,0x3238cf,0x276669,0x9f7a1,0x68c39d,0xf83b5,0x522d6b,0x5563a9,0x69a897,0x167c39,0x6e9907,0x7a1a53]),
(29,#[0x1,0x1e9fd3c7,0x1ba75abf,0x1fff28cd,0x1b6e65fd,0x194b7f6f,0xeeafaf9,0xf57edab,0x1e39f7f1,0x16fe4f75,0x1f5d967d,0x37f7bc7,0x17e6f763,0x143fab7f,0x16f9ccef,0x1dcce7db,0x1fb57f0b,0x11bbd9fb,0x18f7bfb1,0xf9a6ebf,0xbbc9fdb,0x3fbe71f,0x156dfabd,0x7d7d5dd,0x1dbfb4a7,0xfe99db7,0xcc53fff,0x1f56b977,0x18f2fe5f]),
(31,#[0x7fffffff,0x3775042d,0xa3a2e73,0x62c3a653,0x4dc1f8d,0x1a2f94c3,0x6c1cb10f,0x48bb6515,0x175e2f1,0x5a167199,0x439858af,0x2b63528d,0x6da102f5,0x16c291ed,0x34918b9b,0x44fe602b,0x54067f23,0x59d1892d,0x37894369,0x2f4085b7,0x314ac6d5,0x751a19c3,0x198e685b,0xf47ae81,0x28a6dd13,0x708d3837,0x4329f459,0x31f83b21,0x4a65c347,0x4e745c51,0x3420aeed])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 14401 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 14401 basis (-321) (-258)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 14401 basis (-257) (-194)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 14401 basis (-193) (-130)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 14401 basis (-129) (-66)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 14401 basis (-65) (-2)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 14401 basis (-1) 62=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 14401 basis 63 126=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 14401 basis 127 190=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 14401 basis 191 254=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 14401 basis 255 318=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 14401 basis 319 326=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear14401x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 14401 1728180 1557943064733=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-321)) (u:=326) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-258)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-194)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-130)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-66)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-2)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤62
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤126
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤190
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤254
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤318
  · exact zone_clear z9 (by omega) h9
  exact zone_clear z10 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
