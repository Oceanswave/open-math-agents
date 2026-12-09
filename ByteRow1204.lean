import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_0:sectionPass 1204 0 42=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_42:sectionPass 1204 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_45:sectionPass 1204 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_48:sectionPass 1204 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_51:sectionPass 1204 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_54:sectionPass 1204 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_57:sectionPass 1204 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_60:sectionPass 1204 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_63:sectionPass 1204 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_66:sectionPass 1204 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_69:sectionPass 1204 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_72:sectionPass 1204 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_75:sectionPass 1204 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_78:sectionPass 1204 78 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_81:sectionPass 1204 81 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_84:sectionPass 1204 84 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_87:sectionPass 1204 87 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_90:sectionPass 1204 90 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_93:sectionPass 1204 93 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_96:sectionPass 1204 96 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_99:sectionPass 1204 99 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_102:sectionPass 1204 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_106:sectionPass 1204 106 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_109:sectionPass 1204 109 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_112:sectionPass 1204 112 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_115:sectionPass 1204 115 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_118:sectionPass 1204 118 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_121:sectionPass 1204 121 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_124:sectionPass 1204 124 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_127:sectionPass 1204 127 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1204_130:sectionPass 1204 130 43=true := by decide +kernel
theorem checkRow1204:slicePass sieveCap 1204=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h42:j<42
  · exact section_at cert1204_0 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1204_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1204_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1204_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1204_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1204_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1204_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1204_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1204_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1204_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert1204_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1204_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1204_75 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert1204_78 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1204_81 (by omega) (by omega)
  by_cases h87:j<87
  · exact section_at cert1204_84 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1204_87 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1204_90 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert1204_93 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1204_96 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1204_99 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1204_102 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1204_106 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert1204_109 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1204_112 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1204_115 (by omega) (by omega)
  by_cases h121:j<121
  · exact section_at cert1204_118 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1204_121 (by omega) (by omega)
  by_cases h127:j<127
  · exact section_at cert1204_124 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1204_127 (by omega) (by omega)
  exact section_at cert1204_130 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
