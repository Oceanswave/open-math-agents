import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_0:sectionPass 1720 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_4:sectionPass 1720 4 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_8:sectionPass 1720 8 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_12:sectionPass 1720 12 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_16:sectionPass 1720 16 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_20:sectionPass 1720 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_24:sectionPass 1720 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_28:sectionPass 1720 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_32:sectionPass 1720 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_36:sectionPass 1720 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_40:sectionPass 1720 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_44:sectionPass 1720 44 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_108:sectionPass 1720 108 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_172:sectionPass 1720 172 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1720_236:sectionPass 1720 236 10=true := by decide +kernel
theorem checkRow1720:slicePass sieveCap 1720=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h4:j<4
  · exact section_at cert1720_0 (by omega) (by omega)
  by_cases h8:j<8
  · exact section_at cert1720_4 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1720_8 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert1720_12 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1720_16 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1720_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1720_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1720_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1720_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1720_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1720_40 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1720_44 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1720_108 (by omega) (by omega)
  by_cases h236:j<236
  · exact section_at cert1720_172 (by omega) (by omega)
  exact section_at cert1720_236 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
