import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨2533351,249966,585569,56547,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa,0xffff,0xaaaa]),
(3,#[0x1,0x6,0x6]),
(5,#[0x1,0x18,0xa,0x14,0x6]),
(7,#[0x7f,0x7,0x15,0x49,0x13,0x29,0x61]),
(11,#[0x7ff,0x51c,0x370,0x346,0x5a2,0x6d0,0xb6,0x45a,0x62c,0xec,0x38a]),
(13,#[0x1,0x1ede,0x1bf6,0x17fa,0x1f3e,0xffc,0x1dee,0x1dee,0xffc,0x1f3e,0x17fa,0x1bf6,0x1ede]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x1d03d,0x2f71,0x296d1,0x5158b,0x4a45b,0x4d923,0x3470d,0x36067,0x63985,0x219c7,0x6606d,0x30e2d,0x449b3,0x5a253,0x51a8b,0xb695,0xef41,0x3c0b9]),
(23,#[0x1,0x753c52,0x7a330e,0x17758c,0x2f885e,0x3c6bb0,0x136a7a,0x598ba6,0x48bbd4,0x2963e6,0x4fe528,0x36f862,0x461f6c,0x14a7f2,0x67c694,0x2bdd12,0x65d19a,0x5e56c8,0xdd63c,0x7a11f4,0x31aee8,0x70cc5e,0x4a3cae]),
(29,#[0x1fffffff,0x11dbd76d,0x191f9e7b,0x1d4debc7,0xb5c1fef,0x1be3bd17,0x1ecdd29f,0xfe77a69,0x37dded5,0x1fbd6559,0xf7ba13f,0x4f7375f,0x1ba6c3df,0x1677cfa3,0x17eeb4e9,0x5cb5dfb,0x117cfb9b,0x1ef0d977,0x1ebb3bc9,0x1f2177bd,0x6a9af7f,0xadeefb1,0x597b9fd,0x1e52ecdf,0x1a2f71f7,0x1dfe0eb5,0x18f5ecaf,0x179e7e27,0xdbaf6e3]),
(31,#[0x7fffffff,0x754b4e41,0x3a76308b,0x5e570c15,0xf886a6d,0x4daf4145,0x22f8233b,0x4d0aaf23,0x14ee94d1,0x70db3055,0x30a398bb,0x72b302d3,0xc0dafc5,0x59cd00f5,0x64f7048d,0x159f0cc3,0x4330f9a9,0x3120ef27,0x2f00b39b,0x23f5b031,0x4b40cd4f,0x5d19c50d,0x2a0cdb0f,0xb297729,0x44f550b3,0x5cc41f45,0x2282f5b3,0x365611f1,0x2830ea7b,0x510c6e5d,0x272d2af])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 11441 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 11441 basis (-221) (-158)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 11441 basis (-157) (-94)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 11441 basis (-93) (-30)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 11441 basis (-29) 34=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 11441 basis 35 98=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 11441 basis 99 162=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 11441 basis 163 226=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 11441 basis 227 290=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 11441 basis 291 354=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 11441 basis 355 418=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 11441 basis 419 482=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 11441 basis 483 518=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear11441x7 : slope [16,3,5,7,11,13,17,19,23,29,31] 11441 1223759 539530567663=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-221)) (u:=518) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-158)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-94)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-30)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤34
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤98
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤162
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤226
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤290
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤354
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤418
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤482
  · exact zone_clear z10 (by omega) h10
  exact zone_clear z11 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
