import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_0:sectionPass 1688 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_64:sectionPass 1688 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_128:sectionPass 1688 128 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_192:sectionPass 1688 192 18=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_210:sectionPass 1688 210 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_213:sectionPass 1688 213 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_216:sectionPass 1688 216 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_219:sectionPass 1688 219 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_222:sectionPass 1688 222 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_225:sectionPass 1688 225 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_228:sectionPass 1688 228 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_231:sectionPass 1688 231 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_234:sectionPass 1688 234 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1688_237:sectionPass 1688 237 5=true := by decide +kernel
theorem checkRow1688:slicePass sieveCap 1688=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1688_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1688_64 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1688_128 (by omega) (by omega)
  by_cases h210:j<210
  · exact section_at cert1688_192 (by omega) (by omega)
  by_cases h213:j<213
  · exact section_at cert1688_210 (by omega) (by omega)
  by_cases h216:j<216
  · exact section_at cert1688_213 (by omega) (by omega)
  by_cases h219:j<219
  · exact section_at cert1688_216 (by omega) (by omega)
  by_cases h222:j<222
  · exact section_at cert1688_219 (by omega) (by omega)
  by_cases h225:j<225
  · exact section_at cert1688_222 (by omega) (by omega)
  by_cases h228:j<228
  · exact section_at cert1688_225 (by omega) (by omega)
  by_cases h231:j<231
  · exact section_at cert1688_228 (by omega) (by omega)
  by_cases h234:j<234
  · exact section_at cert1688_231 (by omega) (by omega)
  by_cases h237:j<237
  · exact section_at cert1688_234 (by omega) (by omega)
  exact section_at cert1688_237 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
