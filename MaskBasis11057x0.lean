import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨14200859,751238,93207,37510,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x1a,0xe,0x1c,0x16]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x7ff,0x7c0,0x2aa,0x5a4,0x4cc,0x1c6,0x638,0x332,0x25a,0x554,0x3e]),
(13,#[0x1,0x102c,0xc50,0x644,0x1380,0x1504,0x10b0,0x342,0x82a,0x72,0x898,0x28c,0xd02]),
(17,#[0x1ffff,0x12e9f,0xc37f,0x17679,0x13d57,0x1dc3b,0x9fcb,0xded5,0x193bd,0xf727,0xaded,0x14fe5,0x170ef,0x1aaf3,0x79bb,0x1fb0d,0x1e5d3]),
(19,#[0x7ffff,0x5cbc0,0x77a08,0x545b4,0x6a2e8,0x76894,0x36712,0x61c5a,0x6dcc0,0x19c74,0x2e398,0x33b6,0x5a386,0x48e6c,0x2916e,0x17456,0x2da2a,0x105ee,0x3d3a]),
(23,#[0x1,0x4ab6a9,0x34cccb,0x71aab1,0x5a70e5,0x4dd05d,0x6e4789,0x67b01b,0x22dc3b,0x73d415,0x20b3f3,0x617bd,0x3de861,0x4fcd05,0x282bcf,0x5c3b45,0x580de7,0x11e277,0x3a0bb3,0x270e5b,0xd558f,0x53332d,0x156d53]),
(29,#[0x1,0x18efcdee,0x1a53f6fe,0x17edab7a,0x1f34dd7e,0x1fee9d6a,0xcefb7ce,0xa7ffecc,0x1bf93dd6,0x1f1fdf38,0xbfbb6e6,0x15fc2ff6,0x797f2fe,0xe37f7bc,0x1774fafa,0x17d7cbba,0xf7bfb1c,0x1fd3fa78,0x1bfd0fea,0x19db77f4,0x73efe3e,0x1aef27f6,0xcdfff94,0x1cfb7dcc,0x15ae5dfe,0x1faecb3e,0x17b56dfa,0x1fdbf296,0x1decfdc6]),
(31,#[0x1,0x76712764,0x2e3d3e12,0x7b47a152,0xdfc0ba6,0x462f56ca,0x6e8b312e,0x6b9b4d12,0xe7eeb4,0x13de7518,0x313c58ee,0x2f7a42d8,0x2da984de,0x17c5d8e8,0x38db838e,0x5cb72a2a,0x5454ed3a,0x71c1db1c,0x171ba3e8,0x7b2195b4,0x1b425ef4,0x771a3c8c,0x18ae7bc8,0x2d77e700,0x48b2d9d6,0x748cd176,0x536af462,0x65d03fb0,0x4a85e2de,0x487cbc74,0x26e48e6e])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11057 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11057 basis (-736) (-673)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11057 basis (-672) (-609)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11057 basis (-608) (-545)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11057 basis (-544) (-481)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11057 basis (-480) (-417)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11057 basis (-416) (-353)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11057 basis (-352) (-289)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11057 basis (-288) (-225)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11057 basis (-224) (-161)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11057 basis (-160) (-97)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11057 basis (-96) (-33)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11057 basis (-32) 31=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 11057 basis 32 91=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11057x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 11057 1162668 860343461513=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-736)) (u:=91) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-673)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-609)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-545)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-481)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-417)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-353)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-289)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-225)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-161)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-97)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-33)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤31
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
