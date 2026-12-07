import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨5129797,447778,221047,3751,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x1,0x1]),
(5,#[0x1f,0x15,0x19,0x7,0xb]),
(7,#[0x7f,0x26,0x1c,0x4a,0x52,0x38,0x64]),
(11,#[0x1,0x2e3,0x48f,0x4b9,0x25d,0x12f,0x749,0x3a5,0x1d3,0x713,0x475]),
(13,#[0x1,0xc14,0x390,0x10d0,0x12a,0xc88,0x1902,0x1026,0x44c,0x1520,0x2c2,0x270,0xa0c]),
(17,#[0x1ffff,0x17b93,0x1cba7,0x155bd,0x1ec37,0x5a7f,0x1cdd9,0x1bee1,0xaf3d,0xf3d5,0x1df7,0x6ecf,0x1f969,0x1b0df,0xf6ab,0x1974f,0x1277b]),
(19,#[0x7ffff,0x2386b,0x94ed,0x6e20b,0x5c73,0x28b69,0x68ac5,0x181b7,0x172f,0x1239b,0x59c49,0x74e81,0x6d819,0x23517,0x16d15,0x4e3a1,0x50477,0x37291,0x561c5]),
(23,#[0x7fffff,0xd5672,0x14b726,0xcb99c,0x17249e,0x7048be,0x41e1da,0x1e98e2,0x126b5c,0x613f42,0x6a4574,0x37ca84,0x2153ec,0x2ea256,0x42fc86,0x3ad648,0x471978,0x5b8782,0x7d120e,0x7924e8,0x399d30,0x64ed28,0x4e6ab0]),
(29,#[0x1,0x9d5211,0x11060b89,0x1a083885,0x84d40e1,0x1051310d,0xf604211,0x17030c21,0x1200d689,0x14a204d1,0xd018859,0x1239245,0x12aca101,0x10808b27,0x8f80429,0x50807c5,0x19344043,0x214d53,0x8927121,0x684602d,0x2c8114b,0x45ac013,0x10c303b,0x21081bd,0xc232283,0x1c0ac85,0x8470417,0x4741823,0x212ae41]),
(31,#[0x1,0x6aad4b4a,0x38cd98e6,0x1f8e2a8e,0x4bc0f4b6,0x5564db26,0x6eec0fc,0x3ba8aee,0x759ae514,0xcf927cc,0x73672c34,0x5cb45a74,0x5028fdf8,0x4b5fad20,0x404ededc,0x19c1cc7e,0x7e338398,0x3b7b7202,0x4b5fad2,0x1fbf140a,0x2e5a2d3a,0x2c34e6ce,0x33e49f30,0x28a759ae,0x77515dc0,0x3f037760,0x64db26aa,0x6d2f03d2,0x715471f8,0x6719b31c,0x52d2b556])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10433 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10433 basis (-522) (-459)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10433 basis (-458) (-395)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10433 basis (-394) (-331)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10433 basis (-330) (-267)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10433 basis (-266) (-203)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10433 basis (-202) (-139)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10433 basis (-138) (-75)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10433 basis (-74) (-11)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10433 basis (-10) 53=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10433 basis 54 117=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10433 basis 118 181=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10433 basis 182 245=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10433 basis 246 258=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10433x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 10433 1065648 697832973988=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-522)) (u:=258) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-459)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-395)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-331)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-267)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-203)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-139)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-75)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-11)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤53
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤117
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤181
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤245
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
