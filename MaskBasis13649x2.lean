import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1902385,574833,1238576,324433,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0x33,0xf,0x2b,0x55,0x71,0x4d]),
(11,#[0x7ff,0x346,0xb6,0xec,0x51c,0x5a2,0x45a,0x38a,0x370,0x6d0,0x62c]),
(13,#[0x1,0x177b,0x1ded,0x1e3f,0x1edb,0x19f7,0xff5,0xbfd,0x1be7,0x16df,0x1f1f,0xdef,0x17bb]),
(17,#[0x1ffff,0x14b39,0x18d63,0x1d781,0x1b42d,0x995d,0x1e88b,0x3e33,0xa6d9,0x6d95,0x131f1,0x1445f,0xea65,0xd0b7,0x7af,0x11ac7,0x734b]),
(19,#[0x7ffff,0x139f,0x54175,0x2136d,0x33711,0x184af,0x59471,0x44bc5,0x5a1a3,0x6a361,0x6c57,0x4585b,0x23d23,0xe29b,0x75219,0x8ecd,0x36c85,0x2e82b,0x79c81]),
(23,#[0x7fffff,0x220fb3,0x5d4d05,0x2294bb,0x73a231,0x533235,0x184dc7,0x217bb,0x2e0f89,0x62b2a9,0x260f1b,0x2c0bcb,0x53d035,0x58f065,0x154d47,0x11f075,0x5de841,0x63b219,0x2c4ccb,0xc45cf,0x5d2945,0x20b2bb,0x4df045]),
(29,#[0x1,0x1b6e65fd,0x1e39f7f1,0x17e6f763,0x1fb57f0b,0xbbc9fdb,0x1dbfb4a7,0x18f2fe5f,0x1fff28cd,0xf57edab,0x37f7bc7,0x1dcce7db,0xf9a6ebf,0x7d7d5dd,0x1f56b977,0x1ba75abf,0xeeafaf9,0x1f5d967d,0x16f9ccef,0x18f7bfb1,0x156dfabd,0xcc53fff,0x1e9fd3c7,0x194b7f6f,0x16fe4f75,0x143fab7f,0x11bbd9fb,0x3fbe71f,0xfe99db7]),
(31,#[0x7fffffff,0x1b64a729,0x469f2c61,0x49c8e713,0x247896ab,0x1a0bfa0b,0x7497a185,0x62b0351f,0x49346ec5,0x5d085d99,0x57cc00cf,0x2f0f5445,0x6e21c23b,0x382cfcd,0x2d198b55,0xc5a6b2d,0x34d65a31,0x2ad198b5,0x33f341c1,0x5c438477,0x222af0f5,0x730033eb,0x19ba10bb,0x23762c93,0x78ac0d47,0x2185e92f,0x505fd059,0x55691e25,0x48e71393,0x634f963,0x14e526d9])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13649 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13649 basis (-299) (-236)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13649 basis (-235) (-172)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13649 basis (-171) (-108)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13649 basis (-107) (-44)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13649 basis (-43) 20=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13649 basis 21 84=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13649 basis 85 148=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13649 basis 149 212=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13649 basis 213 276=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13649 basis 277 340=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13649 basis 341 404=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13649 basis 405 468=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13649 basis 469 532=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13649 basis 533 596=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13649 basis 597 645=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13649x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 13649 1594598 1329098695501=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-299)) (u:=645) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-236)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-172)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-108)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-44)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤20
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤84
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤148
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤212
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤276
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤340
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤404
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤468
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤532
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤596
  · exact zone_clear z13 (by omega) h13
  exact zone_clear z14 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
