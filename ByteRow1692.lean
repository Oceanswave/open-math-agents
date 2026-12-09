import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_0:sectionPass 1692 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_64:sectionPass 1692 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_128:sectionPass 1692 128 39=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_167:sectionPass 1692 167 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_171:sectionPass 1692 171 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_175:sectionPass 1692 175 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_179:sectionPass 1692 179 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_183:sectionPass 1692 183 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_187:sectionPass 1692 187 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_191:sectionPass 1692 191 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_195:sectionPass 1692 195 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_199:sectionPass 1692 199 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_203:sectionPass 1692 203 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_207:sectionPass 1692 207 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_211:sectionPass 1692 211 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_215:sectionPass 1692 215 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_219:sectionPass 1692 219 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1692_223:sectionPass 1692 223 19=true := by decide +kernel
theorem checkRow1692:slicePass sieveCap 1692=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1692_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1692_64 (by omega) (by omega)
  by_cases h167:j<167
  · exact section_at cert1692_128 (by omega) (by omega)
  by_cases h171:j<171
  · exact section_at cert1692_167 (by omega) (by omega)
  by_cases h175:j<175
  · exact section_at cert1692_171 (by omega) (by omega)
  by_cases h179:j<179
  · exact section_at cert1692_175 (by omega) (by omega)
  by_cases h183:j<183
  · exact section_at cert1692_179 (by omega) (by omega)
  by_cases h187:j<187
  · exact section_at cert1692_183 (by omega) (by omega)
  by_cases h191:j<191
  · exact section_at cert1692_187 (by omega) (by omega)
  by_cases h195:j<195
  · exact section_at cert1692_191 (by omega) (by omega)
  by_cases h199:j<199
  · exact section_at cert1692_195 (by omega) (by omega)
  by_cases h203:j<203
  · exact section_at cert1692_199 (by omega) (by omega)
  by_cases h207:j<207
  · exact section_at cert1692_203 (by omega) (by omega)
  by_cases h211:j<211
  · exact section_at cert1692_207 (by omega) (by omega)
  by_cases h215:j<215
  · exact section_at cert1692_211 (by omega) (by omega)
  by_cases h219:j<219
  · exact section_at cert1692_215 (by omega) (by omega)
  by_cases h223:j<223
  · exact section_at cert1692_219 (by omega) (by omega)
  exact section_at cert1692_223 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
