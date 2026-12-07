import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨9573767,1409398,248369,207303,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1f,0x19,0xb,0x15,0x7]),
(7,#[0x7f,0x38,0x4a,0x26,0x64,0x52,0x1c]),
(11,#[0x1,0x60f,0x2d5,0x369,0x19b,0x473,0x4e3,0x599,0x16d,0x2b5,0x707]),
(13,#[0x1,0xa9,0x443,0x305,0x1085,0x1205,0x39,0x701,0x813,0x843,0x831,0x1089,0x541]),
(17,#[0x1ffff,0x1536c,0x19cd2,0xc7c6,0xf1ac,0xbf44,0x1781e,0x17532,0x16ed0,0x2dda,0x132ba,0x1e07a,0x8bf4,0xd63c,0x18f8c,0x12ce6,0xdb2a]),
(19,#[0x1,0x2de61,0x49e2b,0x6e991,0x60c6f,0x63ac9,0x3cb89,0x1257b,0x2945f,0x170b7,0x6d0e9,0x7a295,0x5ea49,0x11d3d,0x135c7,0x76307,0x9977,0x54793,0x67b5]),
(23,#[0x1,0x12eb5a,0x4719ec,0x4d563a,0x617e52,0x5b83e2,0x34a766,0x6a25f4,0x7c132e,0x18bb9c,0x27de84,0x392cf8,0x1f349c,0x217be4,0x39dd18,0x74c83e,0x2fa456,0x66e52c,0x47c1da,0x4a7e86,0x5c6ab2,0x3798e2,0x5ad748]),
(29,#[0x1fffffff,0x1b35c75f,0x1a3d39df,0xf8f726f,0xf617bdd,0x17fbe3b,0x17ae16fd,0x1be4fca7,0x17edf159,0x1adeeec9,0x55cafef,0x11d6db9f,0x9be77f1,0x14f3756f,0x1f7ae497,0x1a49d7bf,0x1dabb3cb,0x3fb9f65,0x1e76dae3,0x1dfd4ea9,0x4ddded7,0x6a3edfb,0x194fc9f7,0xfda1d7b,0x171f7fa1,0xef7a1bd,0x1d93bc7d,0x1ee72f17,0x1eb8eb37]),
(31,#[0x1,0x24a1ce7d,0x58749d53,0x4a07dac7,0x63d13b25,0x437cf541,0x71cc503f,0x18aad973,0x2d4fa613,0x18be686d,0x751b3aa1,0x516266f5,0x3b02a5f5,0x1f790369,0x53c19d8d,0x75846d33,0x4cb621af,0x31b983cb,0x16c09ef9,0x2fa540dd,0x2f66468b,0x55cd8af,0x36167d19,0x4865f2b5,0x4e9b5519,0x7c0a338f,0x2af3ec3,0x24dc8bc7,0x635be053,0x4ab92e1b,0x3e738525])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13873 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13873 basis (-699) (-636)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13873 basis (-635) (-572)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13873 basis (-571) (-508)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13873 basis (-507) (-444)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13873 basis (-443) (-380)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13873 basis (-379) (-316)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13873 basis (-315) (-252)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13873 basis (-251) (-188)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13873 basis (-187) (-124)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13873 basis (-123) (-60)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13873 basis (-59) 4=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13873 basis 5 68=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13873 basis 69 123=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13873x1 : slope [16,3,5,7,11,13,17,19,23,29,31] 13873 1634013 909396610184=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-699)) (u:=123) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-636)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-572)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-508)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-444)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-380)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-316)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-252)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-188)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-124)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤(-60)
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤4
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤68
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
