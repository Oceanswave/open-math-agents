import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_0:sectionPass 1701 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_64:sectionPass 1701 64 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_69:sectionPass 1701 69 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_74:sectionPass 1701 74 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_79:sectionPass 1701 79 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_84:sectionPass 1701 84 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_89:sectionPass 1701 89 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_94:sectionPass 1701 94 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_99:sectionPass 1701 99 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_104:sectionPass 1701 104 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_109:sectionPass 1701 109 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_114:sectionPass 1701 114 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_119:sectionPass 1701 119 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_124:sectionPass 1701 124 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_129:sectionPass 1701 129 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_134:sectionPass 1701 134 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_139:sectionPass 1701 139 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_144:sectionPass 1701 144 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_149:sectionPass 1701 149 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_154:sectionPass 1701 154 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_159:sectionPass 1701 159 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_164:sectionPass 1701 164 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_169:sectionPass 1701 169 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_174:sectionPass 1701 174 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_179:sectionPass 1701 179 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_184:sectionPass 1701 184 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1701_189:sectionPass 1701 189 55=true := by decide +kernel
theorem checkRow1701:slicePass sieveCap 1701=true:=by
  apply slice_of_segments
  intro j H
  change j<244 at H
  by_cases h64:j<64
  · exact section_at cert1701_0 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1701_64 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1701_69 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1701_74 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1701_79 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1701_84 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1701_89 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1701_94 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1701_99 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1701_104 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1701_109 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1701_114 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1701_119 (by omega) (by omega)
  by_cases h129:j<129
  · exact section_at cert1701_124 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1701_129 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1701_134 (by omega) (by omega)
  by_cases h144:j<144
  · exact section_at cert1701_139 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1701_144 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1701_149 (by omega) (by omega)
  by_cases h159:j<159
  · exact section_at cert1701_154 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1701_159 (by omega) (by omega)
  by_cases h169:j<169
  · exact section_at cert1701_164 (by omega) (by omega)
  by_cases h174:j<174
  · exact section_at cert1701_169 (by omega) (by omega)
  by_cases h179:j<179
  · exact section_at cert1701_174 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1701_179 (by omega) (by omega)
  by_cases h189:j<189
  · exact section_at cert1701_184 (by omega) (by omega)
  exact section_at cert1701_189 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
