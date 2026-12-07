import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2366632,240427,510087,360907,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0xd,0x13,0x13,0xd]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x1,0x707,0x2b5,0x16d,0x599,0x4e3,0x473,0x19b,0x369,0x2d5,0x60f]),
(13,#[0x1fff,0x19ee,0x1e5e,0xfec,0x1bf4,0x173e,0x16fa,0x17da,0x1f3a,0xbf6,0xdfc,0x1e9e,0x1de6]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x1,0x6c60f,0x68a57,0x12bd9,0x6991d,0x4f6a1,0x571c9,0x74ed,0x38979,0x45727,0x64ea3,0x1e91d,0x372e1,0x138eb,0x56f3,0x38997,0x1bd49,0x6a517,0x70637]),
(23,#[0x1,0x7c392c,0x6ba45a,0x13ef42,0x389bcc,0x2ee70c,0x571aac,0x65df04,0x4fd0d2,0x4d44be,0x1da8f8,0x4a7666,0x666e52,0x1f15b8,0x7d22b2,0x4b0bf2,0x20fba6,0x3558ea,0x30e774,0x33d91c,0x42f7c8,0x5a25d6,0x349c3e]),
(29,#[0x1,0xc144c43,0x12d01885,0x294201f,0x962c811,0x428702b,0x42209d5,0x108bd81,0x1248a123,0x2021e4d,0x15802645,0x3820ba1,0xc17131,0x1818610d,0x5594203,0x1010a6a9,0xc218607,0x323a0c1,0x1741071,0x899006b,0xc9e1011,0x11214493,0x6f4421,0xae41109,0x15038509,0x204d1a5,0x1e010a51,0x84602d3,0x108c8a0d]),
(31,#[0x1,0x671ff028,0x7d2a06ea,0x3693ef20,0x2ab65ccc,0x3ea4a1ce,0x5e7d860a,0x2d7b3234,0x19d8da78,0x6b53e984,0x4ea9d874,0x49b9178e,0x62bc2ae6,0x5846d33e,0xda62f9a,0x3ed63ca,0x53c6b7c0,0x59f465b0,0x7ccb621a,0x67543d46,0x71e89d92,0x2e1b9572,0x2197cad6,0x1e5b1b98,0x2c4cdeb4,0x5061be7a,0x7385257c,0x333a6d54,0x4f7c96c,0x576054be,0x140ff8e6])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 10897 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 10897 basis (-246) (-183)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 10897 basis (-182) (-119)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 10897 basis (-118) (-55)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 10897 basis (-54) 9=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 10897 basis 10 73=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 10897 basis 74 137=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 10897 basis 138 201=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 10897 basis 202 265=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 10897 basis 266 329=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 10897 basis 330 393=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 10897 basis 394 457=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 10897 basis 458 521=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 10897 basis 522 522=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear10897x8 : slope [16,3,5,7,11,13,17,19,23,29,31] 10897 1137523 361498666716=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-246)) (u:=522) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-183)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-119)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-55)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤9
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤73
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤137
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤201
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤265
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤329
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤393
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤457
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤521
  · exact zone_clear z11 (by omega) h11
  exact zone_clear z12 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
