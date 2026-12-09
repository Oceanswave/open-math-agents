import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_0:sectionPass 1693 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_64:sectionPass 1693 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_128:sectionPass 1693 128 26=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_154:sectionPass 1693 154 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_157:sectionPass 1693 157 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_160:sectionPass 1693 160 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_163:sectionPass 1693 163 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_166:sectionPass 1693 166 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_169:sectionPass 1693 169 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_172:sectionPass 1693 172 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_175:sectionPass 1693 175 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_178:sectionPass 1693 178 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_181:sectionPass 1693 181 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_184:sectionPass 1693 184 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_187:sectionPass 1693 187 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_190:sectionPass 1693 190 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_193:sectionPass 1693 193 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_196:sectionPass 1693 196 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_199:sectionPass 1693 199 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_202:sectionPass 1693 202 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_205:sectionPass 1693 205 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_208:sectionPass 1693 208 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_211:sectionPass 1693 211 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_214:sectionPass 1693 214 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_217:sectionPass 1693 217 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1693_220:sectionPass 1693 220 23=true := by decide +kernel
theorem checkRow1693:slicePass sieveCap 1693=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1693_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1693_64 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1693_128 (by omega) (by omega)
  by_cases h157:j<157
  · exact section_at cert1693_154 (by omega) (by omega)
  by_cases h160:j<160
  · exact section_at cert1693_157 (by omega) (by omega)
  by_cases h163:j<163
  · exact section_at cert1693_160 (by omega) (by omega)
  by_cases h166:j<166
  · exact section_at cert1693_163 (by omega) (by omega)
  by_cases h169:j<169
  · exact section_at cert1693_166 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1693_169 (by omega) (by omega)
  by_cases h175:j<175
  · exact section_at cert1693_172 (by omega) (by omega)
  by_cases h178:j<178
  · exact section_at cert1693_175 (by omega) (by omega)
  by_cases h181:j<181
  · exact section_at cert1693_178 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1693_181 (by omega) (by omega)
  by_cases h187:j<187
  · exact section_at cert1693_184 (by omega) (by omega)
  by_cases h190:j<190
  · exact section_at cert1693_187 (by omega) (by omega)
  by_cases h193:j<193
  · exact section_at cert1693_190 (by omega) (by omega)
  by_cases h196:j<196
  · exact section_at cert1693_193 (by omega) (by omega)
  by_cases h199:j<199
  · exact section_at cert1693_196 (by omega) (by omega)
  by_cases h202:j<202
  · exact section_at cert1693_199 (by omega) (by omega)
  by_cases h205:j<205
  · exact section_at cert1693_202 (by omega) (by omega)
  by_cases h208:j<208
  · exact section_at cert1693_205 (by omega) (by omega)
  by_cases h211:j<211
  · exact section_at cert1693_208 (by omega) (by omega)
  by_cases h214:j<214
  · exact section_at cert1693_211 (by omega) (by omega)
  by_cases h217:j<217
  · exact section_at cert1693_214 (by omega) (by omega)
  by_cases h220:j<220
  · exact section_at cert1693_217 (by omega) (by omega)
  exact section_at cert1693_220 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
