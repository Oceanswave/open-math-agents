import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_0:sectionPass 1691 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_64:sectionPass 1691 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_128:sectionPass 1691 128 49=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_177:sectionPass 1691 177 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_180:sectionPass 1691 180 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_183:sectionPass 1691 183 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_186:sectionPass 1691 186 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_189:sectionPass 1691 189 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_192:sectionPass 1691 192 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_195:sectionPass 1691 195 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_198:sectionPass 1691 198 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_201:sectionPass 1691 201 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_204:sectionPass 1691 204 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_207:sectionPass 1691 207 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_210:sectionPass 1691 210 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_213:sectionPass 1691 213 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_216:sectionPass 1691 216 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_219:sectionPass 1691 219 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_222:sectionPass 1691 222 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_225:sectionPass 1691 225 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1691_228:sectionPass 1691 228 14=true := by decide +kernel
theorem checkRow1691:slicePass sieveCap 1691=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1691_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1691_64 (by omega) (by omega)
  by_cases h177:j<177
  · exact section_at cert1691_128 (by omega) (by omega)
  by_cases h180:j<180
  · exact section_at cert1691_177 (by omega) (by omega)
  by_cases h183:j<183
  · exact section_at cert1691_180 (by omega) (by omega)
  by_cases h186:j<186
  · exact section_at cert1691_183 (by omega) (by omega)
  by_cases h189:j<189
  · exact section_at cert1691_186 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1691_189 (by omega) (by omega)
  by_cases h195:j<195
  · exact section_at cert1691_192 (by omega) (by omega)
  by_cases h198:j<198
  · exact section_at cert1691_195 (by omega) (by omega)
  by_cases h201:j<201
  · exact section_at cert1691_198 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1691_201 (by omega) (by omega)
  by_cases h207:j<207
  · exact section_at cert1691_204 (by omega) (by omega)
  by_cases h210:j<210
  · exact section_at cert1691_207 (by omega) (by omega)
  by_cases h213:j<213
  · exact section_at cert1691_210 (by omega) (by omega)
  by_cases h216:j<216
  · exact section_at cert1691_213 (by omega) (by omega)
  by_cases h219:j<219
  · exact section_at cert1691_216 (by omega) (by omega)
  by_cases h222:j<222
  · exact section_at cert1691_219 (by omega) (by omega)
  by_cases h225:j<225
  · exact section_at cert1691_222 (by omega) (by omega)
  by_cases h228:j<228
  · exact section_at cert1691_225 (by omega) (by omega)
  exact section_at cert1691_228 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
