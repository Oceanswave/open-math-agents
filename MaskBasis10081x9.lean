import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨7843747,470502,127393,53685,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0x11,0x9,0x5,0x3]),
(7,#[0x7f,0x49,0x61,0x15,0x29,0x7,0x13]),
(11,#[0x1,0x58e,0x27c,0x74c,0x5d2,0x4f4,0x2f2,0x4ba,0x32e,0x3e4,0x71a]),
(13,#[0x1fff,0x2a0,0x422,0x106,0x484,0x1240,0x1c,0xe00,0x92,0x848,0x1820,0x1108,0x150]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x563b8,0x767c0,0x19736,0x7f282,0x1e1d6,0x52d36,0x79a4c,0x6eaa4,0x29de8,0x17b94,0x25576,0x3259e,0x6cb4a,0x6b878,0x414fe,0x6ce98,0x3e6e,0x1dc6a]),
(23,#[0x1,0xb87dc,0x15dbd0,0x641af6,0x4773a2,0x539cd8,0x6c7516,0x3e643a,0x256e2e,0x36b558,0x725bc2,0x7c859c,0x39a13e,0x43da4e,0x1aad6c,0x7476a4,0x5c267c,0x68ae36,0x1b39ca,0x45cee2,0x6f5826,0xbdba8,0x3be1d0]),
(29,#[0x1fffffff,0x1e3adb73,0x1be53f27,0x1dd7b0bd,0xf7fa49d,0xf1f7b27,0xf8acdfb,0x1d4ea9ef,0x6b8ebfb,0x6f9dfc5,0x17ed0ebd,0x1617fbe3,0x12fb5767,0x18bfb9cb,0xec9d6f7,0x1bdae4dd,0x14e77f47,0x19bab7d3,0x11f7fa1b,0xf5c2dfb,0x8fee7d9,0x17f5c759,0x1de55caf,0x17ecd47d,0x1937be3d,0xe497fbd,0xf437aef,0x193f29f7,0x13b6d71f]),
(31,#[0x1,0x7aa7438c,0x3a8dc87a,0x1bfa2ac2,0x5ac895e6,0x14e5df12,0x6cefa8c,0x7be446e,0x6399f494,0x2c7c259e,0x5375a926,0x6c74d266,0x556ce0f8,0x2fd68d30,0x103a9efc,0x49c358be,0x7d1ac392,0x3f795c08,0xcb16bf4,0x1f0736aa,0x664b2e36,0x6495aeca,0x79a43e34,0x292f99c6,0x76227de0,0x315f7360,0x48fba728,0x67a9135a,0x43545fd8,0x5e13b15c,0x31c2e55e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10081 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10081 basis (-608) (-545)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10081 basis (-544) (-481)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10081 basis (-480) (-417)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10081 basis (-416) (-353)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10081 basis (-352) (-289)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10081 basis (-288) (-225)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10081 basis (-224) (-161)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10081 basis (-160) (-97)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10081 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10081 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10081 basis 32 95=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10081 basis 96 159=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10081 basis 160 164=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10081x9 : slope [16,3,5,7,11,13,17,19,23,29,31] 10081 1012174 306996163652=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-608)) (u:=164) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-545)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-481)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-417)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-353)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-289)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-225)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-161)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-97)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-33)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤31
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤95
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤159
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
