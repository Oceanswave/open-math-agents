import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def basis : Frame:=⟨1952901,456806,1004345,597262,1⟩
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def data : Tables:=[(16,#[0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555,0xffff,0x5555]),
(3,#[0x7,0x2,0x4]),
(5,#[0x1,0xf,0x17,0x1b,0x1d]),
(7,#[0x7f,0x61,0x29,0x13,0x49,0x15,0x7]),
(11,#[0x1,0x35c,0x1f2,0x2e6,0x52e,0x792,0x49e,0x74a,0x674,0x4f8,0x3ac]),
(13,#[0x1,0x283,0x27,0x10b,0x415,0x261,0x4d,0xc81,0x191,0xa09,0x1421,0x1901,0x1051]),
(17,#[0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff]),
(19,#[0x7ffff,0x12bcc,0x570d8,0x44766,0x273e0,0x38d94,0x71616,0x6c856,0x5d6a0,0x58978,0x1e91a,0x56ba,0x6a136,0x6868e,0x29b1c,0x7ce4,0x66e22,0x1b0ea,0x33d48]),
(23,#[0x1,0x2de5d,0x5419f3,0x4c36f1,0x637507,0x51c6d3,0x34f50b,0x2ae173,0x390a3f,0x35b991,0x3653a5,0x7704d9,0x1b20ef,0x25ca6d,0x99dad,0x7c509d,0x4e8755,0x50af2d,0x4b638b,0x60aec7,0xf6c33,0x4f982b,0x3a7b41]),
(29,#[0x1,0x14062165,0xc8114b1,0x7548441,0x3924509,0xb004c8b,0xb89883,0x8406559,0x103b0861,0x2174107,0x12784045,0xf442103,0x1426a07,0x51f0085,0x16119141,0xa2621b,0x8403e29,0x181590a1,0x102108bd,0x8808793,0x1820ba11,0x1843703,0x6a98085,0x10464741,0x144c8035,0x4289271,0x884ab9,0x34a204d,0x9a1180b]),
(31,#[0x1,0x4ae043f7,0x308dfd15,0x192cb8db,0x5f5181b3,0x46525f33,0x47c259e5,0x539448fb,0x62ab6707,0x4ec572f,0x317d270d,0x4f54e871,0x316bf419,0x2f35ac89,0x324ad765,0x7911b83d,0x3c1d889f,0x26eb524d,0x1135acf5,0x182fd68d,0xe172af3,0x30e4be8d,0x74ea3721,0x60e6d547,0x5f1229cb,0x279a43e3,0x4cfa4a63,0x4d818afb,0x5b1d3499,0x28bfb10d,0x6fc20753])]
set_option maxRecDepth 30000 in
private theorem tables : make mods 13073 basis=data := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z0 : zone data 13073 basis (-271) (-208)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z1 : zone data 13073 basis (-207) (-144)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z2 : zone data 13073 basis (-143) (-80)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z3 : zone data 13073 basis (-79) (-16)=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z4 : zone data 13073 basis (-15) 48=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z5 : zone data 13073 basis 49 112=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z6 : zone data 13073 basis 113 176=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z7 : zone data 13073 basis 177 240=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z8 : zone data 13073 basis 241 304=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z9 : zone data 13073 basis 305 368=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z10 : zone data 13073 basis 369 432=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z11 : zone data 13073 basis 433 496=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z12 : zone data 13073 basis 497 560=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem z13 : zone data 13073 basis 561 595=false := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem clear13073x5 : slope [16,3,5,7,11,13,17,19,23,29,31] 13073 1494730 861585155945=false := by
  apply clear_frame (f:=basis) (by decide +kernel) tables (l:=(-271)) (u:=595) (by decide) (by decide)
  intro n lo hi
  by_cases h0 : n≤(-208)
  · exact zone_clear z0 (by omega) h0
  by_cases h1 : n≤(-144)
  · exact zone_clear z1 (by omega) h1
  by_cases h2 : n≤(-80)
  · exact zone_clear z2 (by omega) h2
  by_cases h3 : n≤(-16)
  · exact zone_clear z3 (by omega) h3
  by_cases h4 : n≤48
  · exact zone_clear z4 (by omega) h4
  by_cases h5 : n≤112
  · exact zone_clear z5 (by omega) h5
  by_cases h6 : n≤176
  · exact zone_clear z6 (by omega) h6
  by_cases h7 : n≤240
  · exact zone_clear z7 (by omega) h7
  by_cases h8 : n≤304
  · exact zone_clear z8 (by omega) h8
  by_cases h9 : n≤368
  · exact zone_clear z9 (by omega) h9
  by_cases h10 : n≤432
  · exact zone_clear z10 (by omega) h10
  by_cases h11 : n≤496
  · exact zone_clear z11 (by omega) h11
  by_cases h12 : n≤560
  · exact zone_clear z12 (by omega) h12
  exact zone_clear z13 (by omega) hi
end PowerfulEuclid.Cube.Primitive.Masks
