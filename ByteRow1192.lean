import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1192_0:sectionPass 1192 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1192_64:sectionPass 1192 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1192_128:sectionPass 1192 128 40=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1192_168:sectionPass 1192 168 3=true := by decide +kernel
theorem checkRow1192:slicePass sieveCap 1192=true:=by
  apply slice_of_segments
  intro j H
  change j<171 at H
  by_cases h64:j<64
  · exact section_at cert1192_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1192_64 (by omega) (by omega)
  by_cases h168:j<168
  · exact section_at cert1192_128 (by omega) (by omega)
  exact section_at cert1192_168 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
