import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨13975405,652964,175257,170579,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0x5,0x11,0x3,0x9]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x173,0x527,0x9f,0x635,0x3a9,0x15d,0x2c7,0x791,0x64b,0x4e9]),
(13,#[0x1,0x1016,0x914,0x1448,0x318,0x5a0,0x18c0,0xc6,0x168,0x630,0x48a,0xa24,0x1a02]),
(17,#[0x1,0x12bba,0x1c766,0x1d6b8,0x1bc1e,0xd97a,0xedca,0x9ef2,0xa3fc,0xff14,0x13de4,0x14edc,0x17a6c,0x1e0f6,0x75ae,0x19b8e,0x17752]),
(19,#[0x7ffff,0x1ed30,0x12f8a,0xdcb2,0x560ce,0x63156,0x4f2e,0x7a60a,0x272d4,0x2d89c,0x391b4,0x2b4e4,0x5065e,0x74f20,0x6a8c6,0x7306a,0x4d3b0,0x51f48,0xcb78]),
(23,#[0x7fffff,0x636983,0x694a2d,0x3b042f,0x6c8671,0xf3a23,0x1a8e55,0x5107d9,0x3cb581,0x2caed,0x44ae0f,0x9996b,0x569991,0x707523,0x375341,0x1ad3d,0x1be08b,0x2a7159,0x445cf1,0xe6137,0x7420dd,0x345297,0x4196c7]),
(29,#[0x1fffffff,0x14462288,0xc84c0e0,0xe700700,0x12825482,0x981c0c8,0x2b5a800,0x700738,0x19324024,0x9920126,0x120a504a,0xb0c3410,0x462288a,0x30d0416,0x15ad40,0xad6a00,0x1a082c30,0x14451188,0x20b0c34,0x14829412,0x19201264,0x9009326,0x7380380,0x56b50,0x4c0e064,0x104a9052,0x38039c,0x1c0c84c,0x451188a]),
(31,#[0x7fffffff,0x6a08c9f9,0x78c955c1,0x172cfa05,0x3b91f083,0x4730ab17,0x576e08b1,0x13369a39,0x5f8ac207,0xcc16d67,0x646f0b15,0x5d94a615,0x226a6da9,0x682d8f29,0x434e0f69,0x3901754f,0x72ae809d,0x16f072c3,0x14f1b417,0x15b65645,0x286529bb,0x28d0f627,0x66b68331,0x604351fb,0x1c596cc9,0xd1076eb,0x68d50ce3,0x410f89dd,0x205f34e9,0x3aa931f,0x1f931057])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13681 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13681 basis (-338) (-275)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13681 basis (-274) (-211)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13681 basis (-210) (-147)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13681 basis (-146) (-83)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13681 basis (-82) (-19)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13681 basis (-18) 45=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13681 basis 46 90=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13681x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13681 1600209 99076783705=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-338)) (u:=90) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-275)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-211)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-147)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-83)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-19)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤45
  · exact zone_clear z5 (by omega) h5
  exact zone_clear z6 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
