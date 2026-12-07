import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3558024,745585,354063,92137,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0x29,0x49,0x7,0x61,0x13,0x15]),
(11,#[0x1,0xe7,0x41f,0x4d9,0x355,0x52d,0x34b,0x2ad,0x1b3,0x783,0x671]),
(13,#[0x1,0x322,0x42c,0x80e,0x4d0,0x1062,0x254,0xa90,0x1182,0x2c8,0x1c04,0xd08,0x1130]),
(17,#[0x1,0x1ccfb,0xfd6d,0x1fb1b,0x13ef9,0x1b1bf,0x1abe7,0xaf9f,0xd7eb,0x15fad,0x1e7d5,0x19f57,0x1f637,0x7df3,0x1637f,0xdafd,0x17ccf]),
(19,#[0x7ffff,0x71166,0x3b434,0x7a468,0xadb2,0x4e7c,0x2bcc2,0x751b0,0x14d8e,0x5ae82,0x4175a,0x71b28,0xd8ae,0x433d4,0x3e720,0x4db50,0x1625e,0x2c2dc,0x6688e]),
(23,#[0x1,0x2922ef,0xcd65d,0x278a5d,0x14b1f3,0x48bcad,0x4c3bd1,0x7e5289,0x3758f,0x461775,0x70c4db,0x508fa7,0x65f10b,0x5b230f,0x2ee863,0x71aec1,0x114a7f,0xbdc33,0x353d13,0x4f8d29,0x3a51e5,0x3a6b31,0x774495]),
(29,#[0x1fffffff,0x1367fcd9,0x1d78f1eb,0x66f77b3,0x1f89fe47,0xdf692df,0x15b5e7ad,0x16fc3e1f,0x1ffe121f,0x1b7ab5ab,0x38ef9f7,0x199de73d,0x1c9f6cdb,0xbf55d75,0xdf6abd5,0xaf55bed,0xbaeabf5,0x16cdbe4f,0xf39ee67,0x1be7dc71,0x156b57b7,0x1e121fff,0x1e1f0fdb,0xd79eb6b,0x1ed25bed,0x189fe47f,0x137bbd99,0x15e3c7af,0x6cff9b3]),
(31,#[0x7fffffff,0x30add94a,0x5b4198e6,0x7c64aae,0x63ca7416,0x7165b324,0x106ee47c,0x2ea9ee4,0x3d1aa19c,0x8b1aedc,0x6f072c32,0x74a05f34,0x56103df8,0x4adb2b22,0x415cfc98,0x1bc2c572,0x4ea343d8,0x193f3a82,0x44d4db52,0x1fbc086a,0x2cfa052e,0x4c34e0f6,0x3b758d10,0x398558bc,0x27795740,0x3e277608,0x24cda68e,0x682e53c6,0x755263e0,0x671982da,0x529bb50c])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10993 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10993 basis (-744) (-681)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10993 basis (-680) (-617)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10993 basis (-616) (-553)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10993 basis (-552) (-489)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10993 basis (-488) (-425)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10993 basis (-424) (-361)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10993 basis (-360) (-297)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10993 basis (-296) (-233)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10993 basis (-232) (-169)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10993 basis (-168) (-105)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10993 basis (-104) (-41)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10993 basis (-40) 23=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10993 basis 24 87=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10993 basis 88 151=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10993 basis 152 215=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10993 basis 216 279=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10993 basis 280 343=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10993 basis 344 353=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10993x2 : slope [16,3,5,7,11,13,17,19,23,29,31] 10993 1152588 1298470514025=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-744)) (u:=353) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-681)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-617)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-553)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-489)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-425)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-361)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-297)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-233)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-169)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-105)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤(-41)
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤23
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤87
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤151
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤215
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤279
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤343
  · exact zone_clear z16 (by omega) h16
  exact zone_clear z17 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
