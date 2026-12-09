import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_0:sectionPass 853 0 24=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_24:sectionPass 853 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_27:sectionPass 853 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_30:sectionPass 853 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_33:sectionPass 853 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_36:sectionPass 853 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_39:sectionPass 853 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_42:sectionPass 853 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_45:sectionPass 853 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_48:sectionPass 853 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_51:sectionPass 853 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_54:sectionPass 853 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_57:sectionPass 853 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_60:sectionPass 853 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_63:sectionPass 853 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_66:sectionPass 853 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_69:sectionPass 853 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_72:sectionPass 853 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_75:sectionPass 853 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_78:sectionPass 853 78 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_81:sectionPass 853 81 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert853_84:sectionPass 853 84 38=true := by decide +kernel
theorem checkRow853:slicePass sieveCap 853=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h24:j<24
  · exact section_at cert853_0 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert853_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert853_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert853_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert853_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert853_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert853_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert853_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert853_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert853_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert853_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert853_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert853_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert853_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert853_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert853_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert853_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert853_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert853_75 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert853_78 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert853_81 (by omega) (by omega)
  exact section_at cert853_84 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
