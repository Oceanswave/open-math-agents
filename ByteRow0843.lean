import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert843_0:sectionPass 843 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert843_64:sectionPass 843 64 55=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert843_119:sectionPass 843 119 2=true := by decide +kernel
theorem checkRow843:slicePass sieveCap 843=true:=by
  apply slice_of_segments
  intro j H
  change j<121 at H
  by_cases h64:j<64
  · exact section_at cert843_0 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert843_64 (by omega) (by omega)
  exact section_at cert843_119 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
