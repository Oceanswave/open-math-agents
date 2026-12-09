import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_0:sectionPass 1690 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_64:sectionPass 1690 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_128:sectionPass 1690 128 60=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_188:sectionPass 1690 188 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_192:sectionPass 1690 192 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_196:sectionPass 1690 196 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_200:sectionPass 1690 200 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_204:sectionPass 1690 204 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_208:sectionPass 1690 208 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_212:sectionPass 1690 212 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_216:sectionPass 1690 216 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_220:sectionPass 1690 220 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_224:sectionPass 1690 224 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_228:sectionPass 1690 228 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1690_232:sectionPass 1690 232 10=true := by decide +kernel
theorem checkRow1690:slicePass sieveCap 1690=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1690_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1690_64 (by omega) (by omega)
  by_cases h188:j<188
  · exact section_at cert1690_128 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1690_188 (by omega) (by omega)
  by_cases h196:j<196
  · exact section_at cert1690_192 (by omega) (by omega)
  by_cases h200:j<200
  · exact section_at cert1690_196 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1690_200 (by omega) (by omega)
  by_cases h208:j<208
  · exact section_at cert1690_204 (by omega) (by omega)
  by_cases h212:j<212
  · exact section_at cert1690_208 (by omega) (by omega)
  by_cases h216:j<216
  · exact section_at cert1690_212 (by omega) (by omega)
  by_cases h220:j<220
  · exact section_at cert1690_216 (by omega) (by omega)
  by_cases h224:j<224
  · exact section_at cert1690_220 (by omega) (by omega)
  by_cases h228:j<228
  · exact section_at cert1690_224 (by omega) (by omega)
  by_cases h232:j<232
  · exact section_at cert1690_228 (by omega) (by omega)
  exact section_at cert1690_232 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
