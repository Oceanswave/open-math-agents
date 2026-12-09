import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_0:sectionPass 1721 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_3:sectionPass 1721 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_6:sectionPass 1721 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_9:sectionPass 1721 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_12:sectionPass 1721 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_15:sectionPass 1721 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_18:sectionPass 1721 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_21:sectionPass 1721 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_24:sectionPass 1721 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_27:sectionPass 1721 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_30:sectionPass 1721 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_33:sectionPass 1721 33 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_97:sectionPass 1721 97 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_161:sectionPass 1721 161 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1721_225:sectionPass 1721 225 22=true := by decide +kernel
theorem checkRow1721:slicePass sieveCap 1721=true:=by
  apply slice_of_segments
  intro j H
  change j<247 at H
  by_cases h3:j<3
  · exact section_at cert1721_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert1721_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert1721_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1721_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1721_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert1721_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1721_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1721_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert1721_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1721_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1721_30 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert1721_33 (by omega) (by omega)
  by_cases h161:j<161
  · exact section_at cert1721_97 (by omega) (by omega)
  by_cases h225:j<225
  · exact section_at cert1721_161 (by omega) (by omega)
  exact section_at cert1721_225 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
