import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_0:sectionPass 1687 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_64:sectionPass 1687 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_128:sectionPass 1687 128 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_192:sectionPass 1687 192 30=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_222:sectionPass 1687 222 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_225:sectionPass 1687 225 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_228:sectionPass 1687 228 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_231:sectionPass 1687 231 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_234:sectionPass 1687 234 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_237:sectionPass 1687 237 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1687_240:sectionPass 1687 240 2=true := by decide +kernel
theorem checkRow1687:slicePass sieveCap 1687=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1687_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1687_64 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1687_128 (by omega) (by omega)
  by_cases h222:j<222
  · exact section_at cert1687_192 (by omega) (by omega)
  by_cases h225:j<225
  · exact section_at cert1687_222 (by omega) (by omega)
  by_cases h228:j<228
  · exact section_at cert1687_225 (by omega) (by omega)
  by_cases h231:j<231
  · exact section_at cert1687_228 (by omega) (by omega)
  by_cases h234:j<234
  · exact section_at cert1687_231 (by omega) (by omega)
  by_cases h237:j<237
  · exact section_at cert1687_234 (by omega) (by omega)
  by_cases h240:j<240
  · exact section_at cert1687_237 (by omega) (by omega)
  exact section_at cert1687_240 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
