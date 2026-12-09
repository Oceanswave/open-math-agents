import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_0:sectionPass 859 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_3:sectionPass 859 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_6:sectionPass 859 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_9:sectionPass 859 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_12:sectionPass 859 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_15:sectionPass 859 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_18:sectionPass 859 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_21:sectionPass 859 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_24:sectionPass 859 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_27:sectionPass 859 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_30:sectionPass 859 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_33:sectionPass 859 33 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert859_97:sectionPass 859 97 26=true := by decide +kernel
theorem checkRow859:slicePass sieveCap 859=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h3:j<3
  · exact section_at cert859_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert859_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert859_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert859_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert859_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert859_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert859_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert859_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert859_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert859_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert859_30 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert859_33 (by omega) (by omega)
  exact section_at cert859_97 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
