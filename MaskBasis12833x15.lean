import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2102365,757484,797341,577058,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x16,0x1c,0xe,0x1a]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x1,0x11f,0x175,0x24f,0x533,0x6b1,0xd7,0x4cb,0x725,0x2e9,0x789]),
(13,#[0x1,0x891,0x303,0x1181,0x2d,0x289,0x80b,0x1405,0x451,0xd01,0x63,0x1031,0x245]),
(17,#[0x1,0x12bba,0x1c766,0x1d6b8,0x1bc1e,0xd97a,0xedca,0x9ef2,0xa3fc,0xff14,0x13de4,0x14edc,0x17a6c,0x1e0f6,0x75ae,0x19b8e,0x17752]),
(19,#[0x7ffff,0x5158b,0x36067,0x30e2d,0xb695,0x1d03d,0x4a45b,0x63985,0x449b3,0xef41,0x2f71,0x4d923,0x219c7,0x5a253,0x3c0b9,0x296d1,0x3470d,0x6606d,0x51a8b]),
(23,#[0x1,0x676e6,0x147c3e,0x2da1f8,0x52257e,0x6954b6,0x9f7c8,0x4ad8da,0x331d5c,0x679b06,0x38c736,0x574ba8,0x15d2ea,0x6ce31c,0x60d9e6,0x3ab8cc,0x5b1b52,0x13ef90,0x6d2a96,0x7ea44a,0x1f85b4,0x7c3e28,0x676e60]),
(29,#[0x1fffffff,0xddded72,0x16db9f8e,0x139dfd1e,0x9f7ca7e,0x16fa79ba,0x1d7b0bde,0x1b8fbfd0,0x124ebdfe,0x170b7ede,0x1de3ef64,0xfb28fee,0xacdfb7c,0x1bfae3ac,0xf7f53aa,0x1572bfbc,0xd71d7f6,0xfb7ecd4,0x1dfc537c,0x9bdf1ee,0x1edfb43a,0x1fef5c92,0x2ff7c76,0x1ef437ae,0x176797da,0x1f94fbe4,0x1e2fee72,0x1c7e76da,0x13adeeec]),
(31,#[0x1,0x5a926a6e,0x36cc965c,0x385cabcc,0x4b3cb1f0,0x47c1cdaa,0x4ec572f0,0x2531ccfa,0x658b5fa0,0x2fec4354,0x707be446,0x795c087e,0x35acf522,0xd9df518,0x58725f46,0x5123ee9c,0x3977c48a,0x62fa4e1a,0x18afb9b0,0x44af35ac,0x7e103a9e,0x6227de0e,0x2ac237f4,0x5fad1a6,0x5f338ca4,0xf4ea372,0x55b383e2,0xf8d3cd2,0x33d53a1c,0x3a69336c,0x7656495a])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12833 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12833 basis (-475) (-412)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12833 basis (-411) (-348)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12833 basis (-347) (-284)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12833 basis (-283) (-220)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12833 basis (-219) (-156)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12833 basis (-155) (-92)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12833 basis (-91) (-28)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12833 basis (-27) 36=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12833 basis 37 100=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12833 basis 101 164=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12833 basis 165 228=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12833 basis 229 292=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12833 basis 293 356=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12833 basis 357 420=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12833 basis 421 484=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12833 basis 485 500=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12833x15 : slope [16,3,5,7,11,13,17,19,23,29,31] 12833 1453758 1283343299799=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-475)) (u:=500) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-412)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-348)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-284)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-220)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-156)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-92)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-28)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤36
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤100
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤164
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤228
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤292
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤356
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤420
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤484
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
