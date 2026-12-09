import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_0:sectionPass 1686 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_64:sectionPass 1686 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_128:sectionPass 1686 128 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_192:sectionPass 1686 192 42=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_234:sectionPass 1686 234 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1686_238:sectionPass 1686 238 4=true := by decide +kernel
theorem checkRow1686:slicePass sieveCap 1686=true:=by
  apply slice_of_segments
  intro j H
  change j<242 at H
  by_cases h64:j<64
  · exact section_at cert1686_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1686_64 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1686_128 (by omega) (by omega)
  by_cases h234:j<234
  · exact section_at cert1686_192 (by omega) (by omega)
  by_cases h238:j<238
  · exact section_at cert1686_234 (by omega) (by omega)
  exact section_at cert1686_238 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
