import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_0:sectionPass 1216 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_3:sectionPass 1216 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_6:sectionPass 1216 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_9:sectionPass 1216 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_12:sectionPass 1216 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_15:sectionPass 1216 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_18:sectionPass 1216 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_21:sectionPass 1216 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_24:sectionPass 1216 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_27:sectionPass 1216 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_30:sectionPass 1216 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_33:sectionPass 1216 33 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_97:sectionPass 1216 97 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1216_161:sectionPass 1216 161 13=true := by decide +kernel
theorem checkRow1216:slicePass sieveCap 1216=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h3:j<3
  · exact section_at cert1216_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert1216_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert1216_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1216_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1216_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert1216_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1216_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1216_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert1216_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1216_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1216_30 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert1216_33 (by omega) (by omega)
  by_cases h161:j<161
  · exact section_at cert1216_97 (by omega) (by omega)
  exact section_at cert1216_161 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
