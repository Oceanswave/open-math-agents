import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2536201,920940,605581,567557,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x4,0x10,0x2,0x8]),
(7,#[0x1,0x2b,0x4d,0xf,0x71,0x33,0x55]),
(11,#[0x1,0x2b5,0x599,0x473,0x369,0x60f,0x707,0x16d,0x4e3,0x19b,0x2d5]),
(13,#[0x1,0xa82,0x226,0x18a,0x434,0x268,0x4e,0x1c80,0x590,0xb08,0x1460,0x1910,0x1054]),
(17,#[0x1ffff,0x1fd86,0x1eabc,0x169fc,0xef72,0x156f6,0x1df70,0x1e6ec,0x13f2e,0x1d3f2,0xdd9e,0x3bee,0x1bdaa,0x13bdc,0xfe5a,0xf55e,0x186fe]),
(19,#[0x7ffff,0x7e0c8,0x2fac0,0x52696,0x4daa8,0x5eb10,0x66196,0x29c3c,0x64e68,0x11d4e,0x72b88,0x16726,0x3c394,0x69866,0x8d7a,0x155b2,0x6964a,0x35f4,0x1307e]),
(23,#[0x7fffff,0x746d21,0x7b2429,0x1bc583,0x3a8e49,0x2e2317,0x13caa5,0x411f47,0x5e98c1,0x6848af,0xda91d,0xd7263,0x464eb1,0x3895b1,0x751217,0x3197b,0x62f883,0x2553c9,0x68c475,0x12715d,0x41a3d9,0x1424df,0x4b62f]),
(29,#[0x1fffffff,0xdff2976,0x6cbbfbc,0x13dcdd7c,0x5f7c77a,0x1edc6dba,0x197b9fd2,0x1b8be7dc,0x109fbdee,0x1707fbd6,0x1ef3cfc4,0x1f62adee,0xb5dfb2e,0x1fdeb2ac,0x1e3f537a,0x17b2bf1e,0xd535efe,0x1d37eeb4,0x1ded51be,0x8fcf3de,0x1af7f83a,0x1def7e42,0xef9f476,0x12fe77a6,0x176d8ede,0x17b8fbe8,0xfaecef2,0xf7f74d8,0x1ba53fec]),
(31,#[0x7fffffff,0x4c55e15c,0x74a13372,0x318f5b50,0x2f259d06,0x5416afc8,0x1b4791aa,0x7b29582c,0x49fb0836,0xfd61ca4,0x66755268,0x467c349c,0x438b646e,0x1c675f80,0x3bca0cd2,0x79f54304,0x20c2af9e,0x4b3053dc,0x1fae638,0x7626d1c2,0x392c3e62,0x164aae66,0x25386bf0,0x6c10df92,0x341a94de,0x5589e2d8,0x13f5682a,0x60b9a4f4,0xadaf18c,0x4ecc852e,0x3a87aa32])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12721 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12721 basis (-593) (-530)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12721 basis (-529) (-466)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12721 basis (-465) (-402)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12721 basis (-401) (-338)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12721 basis (-337) (-274)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12721 basis (-273) (-210)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12721 basis (-209) (-146)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12721 basis (-145) (-82)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12721 basis (-81) (-18)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12721 basis (-17) 46=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12721 basis 47 110=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12721 basis 111 174=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12721 basis 175 238=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12721 basis 239 302=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12721 basis 303 366=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12721 basis 367 389=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12721x0 : slope [16,3,5,7,11,13,17,19,23,29,31] 12721 1434768 1671525178584=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-593)) (u:=389) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-530)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-466)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-402)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-338)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-274)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-210)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-146)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-82)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-18)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤46
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤110
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤174
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤238
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤302
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤366
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
