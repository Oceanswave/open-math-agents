import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨30958913,759708,47101,27143,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x7,0x15,0xb,0x19]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x5d4,0x33a,0x5c6,0x5e4,0x7c4,0x23e,0x27a,0x63a,0x5cc,0x2ba]),
(13,#[0x1,0x720,0x4a8,0x816,0x4c2,0x1842,0x314,0xa30,0x1086,0x10c8,0x1a04,0x548,0x138]),
(17,#[0x1ffff,0xaf3d,0x1277b,0x1bee1,0x1974f,0x1cdd9,0xf6ab,0x5a7f,0x1b0df,0x1ec37,0x1f969,0x155bd,0x6ecf,0x1cba7,0x1df7,0x17b93,0xf3d5]),
(19,#[0x1,0x1f8aa,0x6eec,0x2c69e,0x456da,0x7a178,0x4cb56,0x38d8e,0x65366,0x3bdc,0x3bdc0,0x66ca6,0x71b1c,0x6ad32,0x1e85e,0x5b6a2,0x79634,0x37760,0x551f8]),
(23,#[0x7fffff,0x6b5d80,0x79ca22,0x3a2ca6,0x6e86a4,0x77a1a,0x5acc1c,0x15875a,0x3cec90,0x23cce8,0x442b6e,0xf914e,0x7289f0,0x76d422,0x1733c4,0x9373c,0x5ae1a8,0x38335a,0x585ee0,0x256176,0x65345c,0x44539e,0x1bad6]),
(29,#[0x1,0xa84854a,0x23310c6,0x3870a0a,0x120783c,0x102a8a2a,0x6e00ec,0x825b482,0x15482550,0xa4a4a18,0x8442666,0x1b04992,0xf6f0,0x32664c,0x710608e,0x1c418238,0xc999300,0x3dbc000,0x12648360,0x19990884,0x6149494,0x2a904aa,0x104b6904,0xdc01d80,0x15145502,0xf078120,0x14143870,0x18c23310,0x14a84854]),
(31,#[0x1,0x462e8eb9,0x607c4de9,0x5cb1f207,0x38517ee1,0x1798f057,0x77a48a17,0x1db49317,0x1fd47603,0x384b49eb,0x572a9395,0x1992f4c7,0x6a6e8935,0x732e8359,0x43a78b35,0x24457de9,0x17bea225,0x2cd1e5c3,0x1ac174cf,0x2c917657,0x632f4999,0x29c954eb,0x5792d21d,0x406e2bf9,0x68c92db9,0x685125ef,0x6a0f19e9,0x77e8a1d,0x604f8d3b,0x17b23e07,0x1d717463])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11393 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11393 basis (-681) (-618)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11393 basis (-617) (-554)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11393 basis (-553) (-490)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11393 basis (-489) (-426)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11393 basis (-425) (-362)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11393 basis (-361) (-298)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11393 basis (-297) (-234)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11393 basis (-233) (-170)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11393 basis (-169) (-106)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11393 basis (-105) (-42)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11393 basis (-41) 22=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11393 basis 23 42=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11393x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 11393 1216065 985260208325=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-681)) (u:=42) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-618)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-554)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-490)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-426)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-362)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-298)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-234)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-170)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-106)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-42)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤22
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
