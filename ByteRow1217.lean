import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_0:sectionPass 1217 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_3:sectionPass 1217 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_6:sectionPass 1217 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_9:sectionPass 1217 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_12:sectionPass 1217 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_15:sectionPass 1217 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_18:sectionPass 1217 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_21:sectionPass 1217 21 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_85:sectionPass 1217 85 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1217_149:sectionPass 1217 149 25=true := by decide +kernel
theorem checkRow1217:slicePass sieveCap 1217=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h3:j<3
  · exact section_at cert1217_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert1217_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert1217_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1217_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1217_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert1217_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1217_18 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1217_21 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1217_85 (by omega) (by omega)
  exact section_at cert1217_149 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
