import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨3209395,1189333,813264,34877,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x3,0x5]),
(5,#[0x1,0x9,0x3,0x11,0x5]),
(7,#[0x1,0x71,0x2b,0x33,0x4d,0x55,0xf]),
(11,#[0x1,0x5d2,0x32e,0x58e,0x4f4,0x3e4,0x27c,0x2f2,0x71a,0x74c,0x4ba]),
(13,#[0x1,0xdef,0x16df,0xbfd,0x19f7,0x1e3f,0x177b,0x17bb,0x1f1f,0x1be7,0xff5,0x1edb,0x1ded]),
(17,#[0x1,0x1eb6b,0x1be67,0x1cfab,0xb6bf,0xf9f5,0x1ec6f,0x37fb,0x67df,0x1ef99,0x17fb1,0x1d8df,0xbe7d,0x1f5b5,0x157cf,0x199f7,0x15b5f]),
(19,#[0x1,0x4e8ba,0x24fcc,0x1d29e,0x5d25a,0x7e162,0x46b74,0x19e8e,0x63b64,0x217dc,0x3be84,0x26dc6,0x71798,0x2ed62,0x4687e,0x5a4ba,0x794b8,0x33f24,0x5d172]),
(23,#[0x1,0x6f2f40,0x7dba08,0x170db6,0x6ea2ca,0x6f2a98,0x536f14,0x5f0f12,0x2cf8cc,0x20d5ee,0x6ceb48,0x1cd0ee,0x770b38,0x12d736,0x77ab04,0x331f34,0x48f0fa,0x28f6ca,0x1954f6,0x534576,0x6db0e8,0x105dbe,0x2f4f6]),
(29,#[0x1fffffff,0x9bd78fd,0x174a7fd9,0x12acfef5,0x1dfdd361,0x165cb5df,0x1d767793,0x17bbec55,0x1b8fbe8b,0x1e27bcf3,0xdb1dbd7,0x1d6b83fd,0x1f9de9a5,0x1dd09fbd,0x1cfa3b3b,0x173717cf,0xf7e42ef,0x965ee7f,0xff075af,0x1af6e36d,0x13cf791f,0x145f7c77,0xa8df77b,0x127b9baf,0x1eeb4e9b,0x1b2efef,0xbdfcd53,0x6ff94bb,0xfc7af65]),
(31,#[0x1,0x41959e67,0x61569637,0x7886c4ed,0x6916273d,0x7f4c64a1,0x7a90d479,0x149f9d7,0x2c970779,0x52fccac1,0x3eba64a1,0x11731d79,0x7b989741,0x55f324f,0x55437197,0x56e9ad11,0x8b5976b,0x698ec2ab,0x724cfaa1,0x2e919df,0x1eb8ce89,0x5265d7d,0x3533f4b,0x1ee0e935,0x6b9f9281,0x1e2b095f,0x52632ff,0x3ce46897,0x3723611f,0x6c696a87,0x6679a983])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13841 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13841 basis (-594) (-531)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13841 basis (-530) (-467)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13841 basis (-466) (-403)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13841 basis (-402) (-339)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13841 basis (-338) (-275)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13841 basis (-274) (-211)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13841 basis (-210) (-147)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13841 basis (-146) (-83)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13841 basis (-82) (-19)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13841 basis (-18) 45=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13841 basis 46 109=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13841 basis 110 173=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13841 basis 174 237=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13841 basis 238 301=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 13841 basis 302 365=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 13841 basis 366 406=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13841x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 13841 1628362 313608075490=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-594)) (u:=406) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-531)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-467)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-403)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-339)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-275)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-211)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤(-147)
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤(-83)
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤(-19)
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤45
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤109
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤173
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤237
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤301
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤365
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
