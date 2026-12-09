import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_0:sectionPass 1714 0 15=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_15:sectionPass 1714 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_18:sectionPass 1714 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_21:sectionPass 1714 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_24:sectionPass 1714 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_27:sectionPass 1714 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_30:sectionPass 1714 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_33:sectionPass 1714 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_36:sectionPass 1714 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_39:sectionPass 1714 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_42:sectionPass 1714 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_45:sectionPass 1714 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_48:sectionPass 1714 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_51:sectionPass 1714 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_54:sectionPass 1714 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_57:sectionPass 1714 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_60:sectionPass 1714 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_63:sectionPass 1714 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_66:sectionPass 1714 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_69:sectionPass 1714 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_72:sectionPass 1714 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_75:sectionPass 1714 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_78:sectionPass 1714 78 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_81:sectionPass 1714 81 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_84:sectionPass 1714 84 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_87:sectionPass 1714 87 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_90:sectionPass 1714 90 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_93:sectionPass 1714 93 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_96:sectionPass 1714 96 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_99:sectionPass 1714 99 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_102:sectionPass 1714 102 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_105:sectionPass 1714 105 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_108:sectionPass 1714 108 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_172:sectionPass 1714 172 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1714_236:sectionPass 1714 236 10=true := by decide +kernel
theorem checkRow1714:slicePass sieveCap 1714=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h15:j<15
  · exact section_at cert1714_0 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert1714_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1714_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1714_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert1714_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1714_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1714_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1714_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert1714_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert1714_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1714_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1714_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1714_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1714_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1714_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1714_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1714_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1714_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1714_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert1714_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1714_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1714_75 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert1714_78 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1714_81 (by omega) (by omega)
  by_cases h87:j<87
  · exact section_at cert1714_84 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1714_87 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1714_90 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert1714_93 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1714_96 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1714_99 (by omega) (by omega)
  by_cases h105:j<105
  · exact section_at cert1714_102 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1714_105 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1714_108 (by omega) (by omega)
  by_cases h236:j<236
  · exact section_at cert1714_172 (by omega) (by omega)
  exact section_at cert1714_236 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
