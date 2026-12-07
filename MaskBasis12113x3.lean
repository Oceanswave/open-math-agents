import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2148269,560793,805990,81659,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x1b,0xf,0x1d,0x17]),
(7,#[0x7f,0x1c,0x52,0x64,0x26,0x4a,0x38]),
(11,#[0x7ff,0x266,0x496,0xf8,0x31c,0x52a,0x54a,0x38c,0x1f0,0x692,0x664]),
(13,#[0x1fff,0x7f6,0x15be,0x197e,0xdde,0x1ef2,0x1f5c,0xebe,0x13de,0x1eec,0x1fa6,0x1f6a,0x1bf8]),
(17,#[0x1ffff,0x54db,0x59cd,0x331f,0x158f1,0x1a22f,0x103d7,0x1a995,0xdda1,0x16ed,0xa657,0x1af03,0x1d117,0x3c6b,0x1e331,0xce69,0x16ca9]),
(19,#[0x1,0x44bcb,0x7524d,0x5433d,0x6b271,0x3e8a5,0x72751,0x418df,0x69da1,0x19771,0xee99,0x5b97,0x7b183,0xae4f,0x2517d,0xe4d7,0x3cc2b,0x324af,0x53d23]),
(23,#[0x7fffff,0x2f11c6,0x9fa16,0x26296e,0x4483be,0x237ca8,0x493c5c,0x1cce98,0x2565d4,0x7876a,0x584e6a,0x5ac90e,0x70935a,0x56721a,0x56e1e0,0x2ba6a4,0x197338,0x3a3c92,0x153ec4,0x7dc122,0x769464,0x685f90,0x6388f4]),
(29,#[0x1fffffff,0x1780a90,0x4ceb00,0x18205134,0x14458282,0x4952150,0x1b012510,0x119a0224,0x884c08e,0x580b0e0,0x4831988,0x100a9468,0xe390108,0x1ac09012,0x80e0e30,0x31c1c04,0x120240d6,0x420271c,0x58a5402,0x4663048,0x1c34068,0x1c40c844,0x9101662,0x2292036,0x2a12a48,0x1050688a,0xb228106,0x35cc80,0x25407a0]),
(31,#[0x7fffffff,0x63f07642,0x3d1eba04,0x7a042dba,0x4fe602b8,0x6c6a51aa,0x2ed94564,0x61d329e2,0x20aeed68,0x53e8b30c,0x39a16ccc,0x4a1b4b78,0x18b9b692,0xb15f0e6,0x2c43f60e,0x17398a3a,0x5c519ce8,0x706fc234,0x670fa8d0,0x496d9d18,0x1ed2d852,0x3336859c,0x30cd17ca,0x16b77504,0x4794cb86,0x26a29b74,0x558a5636,0x1d4067f2,0x5db4205e,0x205d78bc,0x426e0fc6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12113 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12113 basis (-418) (-355)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12113 basis (-354) (-291)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12113 basis (-290) (-227)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12113 basis (-226) (-163)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12113 basis (-162) (-99)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12113 basis (-98) (-35)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12113 basis (-34) 29=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12113 basis 30 93=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12113 basis 94 157=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12113 basis 158 221=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12113 basis 222 285=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12113 basis 286 349=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12113 basis 350 413=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12113 basis 414 477=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12113 basis 478 541=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12113 basis 542 601=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12113x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12113 1333145 761043477070=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-418)) (u:=601) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-355)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-291)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-227)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-163)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-99)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-35)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤29
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤93
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤157
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤221
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤285
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤349
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤413
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤477
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤541
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
