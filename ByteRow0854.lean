import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_0:sectionPass 854 0 21=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_21:sectionPass 854 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_24:sectionPass 854 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_27:sectionPass 854 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_30:sectionPass 854 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_33:sectionPass 854 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_36:sectionPass 854 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_39:sectionPass 854 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_42:sectionPass 854 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_45:sectionPass 854 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_48:sectionPass 854 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_51:sectionPass 854 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_54:sectionPass 854 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_57:sectionPass 854 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_60:sectionPass 854 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_63:sectionPass 854 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_66:sectionPass 854 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_69:sectionPass 854 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_72:sectionPass 854 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_75:sectionPass 854 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_78:sectionPass 854 78 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert854_81:sectionPass 854 81 42=true := by decide +kernel
theorem checkRow854:slicePass sieveCap 854=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h21:j<21
  · exact section_at cert854_0 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert854_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert854_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert854_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert854_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert854_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert854_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert854_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert854_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert854_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert854_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert854_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert854_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert854_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert854_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert854_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert854_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert854_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert854_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert854_75 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert854_78 (by omega) (by omega)
  exact section_at cert854_81 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
