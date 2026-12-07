import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1778719,605581,920940,694321,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x7,0x4,0x2]),
(5,#[0x1f,0x2,0x4,0x8,0x10]),
(7,#[0x1,0x35,0x1b,0x63,0x47,0x59,0x2d]),
(11,#[0x1,0x2b5,0x599,0x473,0x369,0x60f,0x707,0x16d,0x4e3,0x19b,0x2d5]),
(13,#[0x1,0x415,0x191,0x1051,0x10b,0xc81,0x1901,0x27,0x4d,0x1421,0x283,0x261,0xa09]),
(17,#[0x1ffff,0x161bf,0x1cf55,0xd3f9,0x1b93b,0xd56f,0x17dc3,0xecf3,0x1a7e5,0x9f97,0x13cdd,0x10efb,0x1daad,0x17277,0x7f2d,0xabcf,0x1f61b]),
(19,#[0x7ffff,0x44c1f,0x2035f,0x15a59,0x59155,0x2f423,0x43369,0x728f,0x33931,0x65711,0x8ea7,0xc9cd,0x714e1,0x16cc3,0x442f5,0x2a89b,0x1a5a9,0x7ac05,0x78323]),
(23,#[0x7fffff,0x612d8b,0x79424d,0x33068f,0x2e9271,0xeba31,0x1e4a55,0x71078b,0xcbd83,0x2242fd,0x44ad8b,0xc9d63,0x46b931,0x51b523,0x3f4245,0x41bd31,0x51e08f,0x2a5279,0xc5d71,0xe4975,0x7160cd,0x32429f,0x51b487]),
(29,#[0x1fffffff,0x6e94ffb,0x10f7f74d,0x193ebb3b,0x1d17b8fb,0x16f5db63,0xf4d2fe7,0x1a3b3be7,0xfc85def,0x1fc1d6bd,0x19e7bc8f,0x16a8df77,0x6fdd69d,0xa9af7f3,0xf657e3d,0xf1fa9bd,0x13fbd655,0xe5aefd9,0x1bbec55b,0x1c4f79e7,0xf5ae0ff,0x1dee84fd,0x19f73717,0x19fd2cbd,0x11b6ebdb,0x17c77a2f,0x17375f27,0xcbbfbc3,0x17fca5d9]),
(31,#[0x7fffffff,0x4ea1ea8c,0x74ecc852,0x182b6bc6,0x7a60b9a4,0x544fd5a,0x16c5589e,0x29bcd06a,0x6fc96c10,0xd7e094e,0x55733164,0x587cc4e4,0x1368e176,0x3f5cc700,0x59829ee4,0x41855f3c,0x3cfaa182,0x2779419a,0xe33afc,0x6e8716c8,0x27233e1a,0x268cceaa,0x72907eb0,0x83693f6,0x560b3d94,0x791aa368,0x5abf22a0,0x259d065e,0x63d6d418,0x4a13372e,0x31578572])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 12721 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 12721 basis (-389) (-326)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 12721 basis (-325) (-262)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 12721 basis (-261) (-198)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 12721 basis (-197) (-134)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 12721 basis (-133) (-70)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 12721 basis (-69) (-6)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 12721 basis (-5) 58=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 12721 basis 59 122=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 12721 basis 123 186=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 12721 basis 187 250=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 12721 basis 251 314=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 12721 basis 315 378=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 12721 basis 379 442=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 12721 basis 443 506=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z14 : zone data 12721 basis 507 570=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z15 : zone data 12721 basis 571 593=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear12721x3 : slope [16,3,5,7,11,13,17,19,23,29,31] 12721 1434768 672191923281=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-389)) (u:=593) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-326)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-262)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-198)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-134)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤(-70)
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤(-6)
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤58
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤122
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤186
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤250
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤314
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤378
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤442
  · exact zone_clear z12 (by omega) h12
  by_cases h13 : n≤506
  · exact zone_clear z13 (by omega) h13
  by_cases h14 : n≤570
  · exact zone_clear z14 (by omega) h14
  exact zone_clear z15 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
