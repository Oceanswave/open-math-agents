import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_0:sectionPass 1707 0 43=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_43:sectionPass 1707 43 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_47:sectionPass 1707 47 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_51:sectionPass 1707 51 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_55:sectionPass 1707 55 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_59:sectionPass 1707 59 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_63:sectionPass 1707 63 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_67:sectionPass 1707 67 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_71:sectionPass 1707 71 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_75:sectionPass 1707 75 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_79:sectionPass 1707 79 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_83:sectionPass 1707 83 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_87:sectionPass 1707 87 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_91:sectionPass 1707 91 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_95:sectionPass 1707 95 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_99:sectionPass 1707 99 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_103:sectionPass 1707 103 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_107:sectionPass 1707 107 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_111:sectionPass 1707 111 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_115:sectionPass 1707 115 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_119:sectionPass 1707 119 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_123:sectionPass 1707 123 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_127:sectionPass 1707 127 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_131:sectionPass 1707 131 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_135:sectionPass 1707 135 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_139:sectionPass 1707 139 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_143:sectionPass 1707 143 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_147:sectionPass 1707 147 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_151:sectionPass 1707 151 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_155:sectionPass 1707 155 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_159:sectionPass 1707 159 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_163:sectionPass 1707 163 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_167:sectionPass 1707 167 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1707_231:sectionPass 1707 231 14=true := by decide +kernel
theorem checkRow1707:slicePass sieveCap 1707=true:=by
  apply slice_of_segments
  intro j H
  change j<245 at H
  by_cases h43:j<43
  · exact section_at cert1707_0 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert1707_43 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1707_47 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1707_51 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1707_55 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1707_59 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert1707_63 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert1707_67 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1707_71 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1707_75 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert1707_79 (by omega) (by omega)
  by_cases h87:j<87
  · exact section_at cert1707_83 (by omega) (by omega)
  by_cases h91:j<91
  · exact section_at cert1707_87 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1707_91 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1707_95 (by omega) (by omega)
  by_cases h103:j<103
  · exact section_at cert1707_99 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert1707_103 (by omega) (by omega)
  by_cases h111:j<111
  · exact section_at cert1707_107 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1707_111 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1707_115 (by omega) (by omega)
  by_cases h123:j<123
  · exact section_at cert1707_119 (by omega) (by omega)
  by_cases h127:j<127
  · exact section_at cert1707_123 (by omega) (by omega)
  by_cases h131:j<131
  · exact section_at cert1707_127 (by omega) (by omega)
  by_cases h135:j<135
  · exact section_at cert1707_131 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1707_135 (by omega) (by omega)
  by_cases h143:j<143
  · exact section_at cert1707_139 (by omega) (by omega)
  by_cases h147:j<147
  · exact section_at cert1707_143 (by omega) (by omega)
  by_cases h151:j<151
  · exact section_at cert1707_147 (by omega) (by omega)
  by_cases h155:j<155
  · exact section_at cert1707_151 (by omega) (by omega)
  by_cases h159:j<159
  · exact section_at cert1707_155 (by omega) (by omega)
  by_cases h163:j<163
  · exact section_at cert1707_159 (by omega) (by omega)
  by_cases h167:j<167
  · exact section_at cert1707_163 (by omega) (by omega)
  by_cases h231:j<231
  · exact section_at cert1707_167 (by omega) (by omega)
  exact section_at cert1707_231 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
