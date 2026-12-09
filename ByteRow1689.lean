import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_0:sectionPass 1689 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_64:sectionPass 1689 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_128:sectionPass 1689 128 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_192:sectionPass 1689 192 8=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_200:sectionPass 1689 200 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_204:sectionPass 1689 204 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_208:sectionPass 1689 208 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_212:sectionPass 1689 212 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_216:sectionPass 1689 216 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_220:sectionPass 1689 220 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_224:sectionPass 1689 224 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_228:sectionPass 1689 228 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1689_232:sectionPass 1689 232 10=true := by decide +kernel
theorem checkRow1689:slicePass sieveCap 1689=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1689_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1689_64 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1689_128 (by omega) (by omega)
  by_cases h200:j<200
  · exact section_at cert1689_192 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1689_200 (by omega) (by omega)
  by_cases h208:j<208
  · exact section_at cert1689_204 (by omega) (by omega)
  by_cases h212:j<212
  · exact section_at cert1689_208 (by omega) (by omega)
  by_cases h216:j<216
  · exact section_at cert1689_212 (by omega) (by omega)
  by_cases h220:j<220
  · exact section_at cert1689_216 (by omega) (by omega)
  by_cases h224:j<224
  · exact section_at cert1689_220 (by omega) (by omega)
  by_cases h228:j<228
  · exact section_at cert1689_224 (by omega) (by omega)
  by_cases h232:j<232
  · exact section_at cert1689_228 (by omega) (by omega)
  exact section_at cert1689_232 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
