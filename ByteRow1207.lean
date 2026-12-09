import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_0:sectionPass 1207 0 30=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_30:sectionPass 1207 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_33:sectionPass 1207 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_36:sectionPass 1207 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_39:sectionPass 1207 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_42:sectionPass 1207 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_45:sectionPass 1207 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_48:sectionPass 1207 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_51:sectionPass 1207 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_54:sectionPass 1207 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_57:sectionPass 1207 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_60:sectionPass 1207 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_63:sectionPass 1207 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_66:sectionPass 1207 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_69:sectionPass 1207 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_72:sectionPass 1207 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_75:sectionPass 1207 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_78:sectionPass 1207 78 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_81:sectionPass 1207 81 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_84:sectionPass 1207 84 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_87:sectionPass 1207 87 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_90:sectionPass 1207 90 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_93:sectionPass 1207 93 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_96:sectionPass 1207 96 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_99:sectionPass 1207 99 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_102:sectionPass 1207 102 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_105:sectionPass 1207 105 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_108:sectionPass 1207 108 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_111:sectionPass 1207 111 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_114:sectionPass 1207 114 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1207_117:sectionPass 1207 117 56=true := by decide +kernel
theorem checkRow1207:slicePass sieveCap 1207=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h30:j<30
  · exact section_at cert1207_0 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1207_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1207_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert1207_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert1207_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1207_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1207_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1207_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1207_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1207_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1207_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1207_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1207_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1207_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert1207_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1207_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1207_75 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert1207_78 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1207_81 (by omega) (by omega)
  by_cases h87:j<87
  · exact section_at cert1207_84 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1207_87 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1207_90 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert1207_93 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1207_96 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1207_99 (by omega) (by omega)
  by_cases h105:j<105
  · exact section_at cert1207_102 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1207_105 (by omega) (by omega)
  by_cases h111:j<111
  · exact section_at cert1207_108 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1207_111 (by omega) (by omega)
  by_cases h117:j<117
  · exact section_at cert1207_114 (by omega) (by omega)
  exact section_at cert1207_117 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
