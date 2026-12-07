import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1265339,164128,865987,403118,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1f,0xb,0x7,0x19,0x15]),
(7,#[0x7f,0x52,0x26,0x38,0x1c,0x64,0x4a]),
(11,#[0x1,0x791,0x3a9,0x527,0x4e9,0x2c7,0x635,0x173,0x64b,0x15d,0x9f]),
(13,#[0x1fff,0xf2f,0x6fd,0xadf,0x15f3,0x1c6f,0x1377,0x1bb3,0x1d8f,0x13eb,0x1ed5,0xfd9,0x1d3d]),
(17,#[0x1,0x1b5fa,0x1f7cc,0xfabe,0x1fada,0x1f3ea,0x6ff6,0x18dfe,0xfbe6,0x19f7c,0x1fec6,0x1bfd8,0x15f3e,0x16d7e,0x1f57c,0xcfbe,0x17eb6]),
(19,#[0x1,0x525d5,0x37193,0x51c67,0x1e3a5,0x15d17,0x2343f,0x6fa11,0x56e91,0x7cc49,0x1233f,0x976b,0x85f7,0x7c2c5,0x68ba9,0x25c79,0x6638b,0x498ed,0x2ba4b]),
(23,#[0x7fffff,0x24b55a,0x1931ce,0x47338a,0x3d25e,0x3ae0f0,0x256a4e,0x68aea2,0x41bf6,0x31233e,0xadda8,0x3e4c32,0x4c327c,0x15bb50,0x7cc48c,0x6fd820,0x457516,0x7256a4,0xf075c,0x7a4bc0,0x51cce2,0x738c98,0x5aad24]),
(29,#[0x1fffffff,0x19f651fd,0x1b0bfdf1,0x7e4fbe5,0x1f79572b,0x1b9cbc5f,0x15eff493,0x1df1ee4d,0x1bbdae4d,0xb37edf1,0xf7a1bd7,0x156fa79b,0x1d9ae3af,0x16d71f9d,0x1edeb85b,0x16875edf,0xe7e3adb,0x1d71d66f,0x16797dab,0x1af617bd,0x3edfb35,0xc9d6f77,0xc9de3ef,0x124bfdeb,0x1e8f4e77,0x153aa7bf,0x9f7c9f9,0x3eff437,0xfe29be7]),
(31,#[0x1,0x3582e99e,0x5e63c15c,0x3715fcc,0x72a9395a,0x9f1a778,0x115f7a52,0x3e26f4e0,0x2f4999c6,0x69262e76,0x4497bf42,0x7449aea6,0x174633ae,0x3cb86b34,0x5fb85c28,0x690ed792,0x49eb7096,0x143a1dfa,0x2cd61d3c,0x75cc62e8,0x6575922e,0x42fde922,0x6e746496,0x639992f4,0x72f647c,0x4a5efa88,0x1ee58f90,0x5a9c954e,0x33fa8ec0,0x3a83c67a,0x799741ac])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10513 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10513 basis (-187) (-124)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10513 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10513 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10513 basis 5 68=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10513 basis 69 132=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10513 basis 133 196=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10513 basis 197 260=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10513 basis 261 324=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10513 basis 325 388=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10513 basis 389 452=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10513 basis 453 516=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10513 basis 517 580=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10513 basis 581 644=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 10513 basis 645 708=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 10513 basis 709 772=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 10513 basis 773 836=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z16 : zone data 10513 basis 837 900=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z17 : zone data 10513 basis 901 964=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z18 : zone data 10513 basis 965 988=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10513x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 10513 1077928 975732681978=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-187)) (u:=988) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-124)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-60)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤4
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤68
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤132
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤196
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤260
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤324
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤388
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤452
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤516
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤580
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤644
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤708
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤772
  · exact zone_clear z14 (by omega) h14
  by_cases h15 : n≤836
  · exact zone_clear z15 (by omega) h15
  by_cases h16 : n≤900
  · exact zone_clear z16 (by omega) h16
  by_cases h17 : n≤964
  · exact zone_clear z17 (by omega) h17
  exact zone_clear z18 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
