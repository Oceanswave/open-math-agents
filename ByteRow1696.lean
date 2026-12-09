import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_0:sectionPass 1696 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_64:sectionPass 1696 64 57=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_121:sectionPass 1696 121 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_124:sectionPass 1696 124 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_127:sectionPass 1696 127 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_130:sectionPass 1696 130 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_133:sectionPass 1696 133 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_136:sectionPass 1696 136 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_139:sectionPass 1696 139 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_142:sectionPass 1696 142 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_145:sectionPass 1696 145 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_148:sectionPass 1696 148 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_151:sectionPass 1696 151 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_154:sectionPass 1696 154 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_157:sectionPass 1696 157 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_160:sectionPass 1696 160 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_163:sectionPass 1696 163 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_166:sectionPass 1696 166 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_169:sectionPass 1696 169 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_172:sectionPass 1696 172 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_175:sectionPass 1696 175 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_178:sectionPass 1696 178 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_181:sectionPass 1696 181 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_184:sectionPass 1696 184 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_187:sectionPass 1696 187 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_190:sectionPass 1696 190 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_193:sectionPass 1696 193 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_196:sectionPass 1696 196 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_199:sectionPass 1696 199 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_202:sectionPass 1696 202 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_205:sectionPass 1696 205 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1696_208:sectionPass 1696 208 35=true := by decide +kernel
theorem checkRow1696:slicePass sieveCap 1696=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1696_0 (by omega) (by omega)
  by_cases h121:j<121
  · exact section_at cert1696_64 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1696_121 (by omega) (by omega)
  by_cases h127:j<127
  · exact section_at cert1696_124 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1696_127 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1696_130 (by omega) (by omega)
  by_cases h136:j<136
  · exact section_at cert1696_133 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1696_136 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1696_139 (by omega) (by omega)
  by_cases h145:j<145
  · exact section_at cert1696_142 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1696_145 (by omega) (by omega)
  by_cases h151:j<151
  · exact section_at cert1696_148 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1696_151 (by omega) (by omega)
  by_cases h157:j<157
  · exact section_at cert1696_154 (by omega) (by omega)
  by_cases h160:j<160
  · exact section_at cert1696_157 (by omega) (by omega)
  by_cases h163:j<163
  · exact section_at cert1696_160 (by omega) (by omega)
  by_cases h166:j<166
  · exact section_at cert1696_163 (by omega) (by omega)
  by_cases h169:j<169
  · exact section_at cert1696_166 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1696_169 (by omega) (by omega)
  by_cases h175:j<175
  · exact section_at cert1696_172 (by omega) (by omega)
  by_cases h178:j<178
  · exact section_at cert1696_175 (by omega) (by omega)
  by_cases h181:j<181
  · exact section_at cert1696_178 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1696_181 (by omega) (by omega)
  by_cases h187:j<187
  · exact section_at cert1696_184 (by omega) (by omega)
  by_cases h190:j<190
  · exact section_at cert1696_187 (by omega) (by omega)
  by_cases h193:j<193
  · exact section_at cert1696_190 (by omega) (by omega)
  by_cases h196:j<196
  · exact section_at cert1696_193 (by omega) (by omega)
  by_cases h199:j<199
  · exact section_at cert1696_196 (by omega) (by omega)
  by_cases h202:j<202
  · exact section_at cert1696_199 (by omega) (by omega)
  by_cases h205:j<205
  · exact section_at cert1696_202 (by omega) (by omega)
  by_cases h208:j<208
  · exact section_at cert1696_205 (by omega) (by omega)
  exact section_at cert1696_208 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
