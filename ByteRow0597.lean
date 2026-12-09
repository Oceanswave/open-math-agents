import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert597_0:sectionPass 597 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert597_64:sectionPass 597 64 11=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert597_75:sectionPass 597 75 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert597_79:sectionPass 597 79 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert597_83:sectionPass 597 83 3=true := by decide +kernel
theorem checkRow597:slicePass sieveCap 597=true:=by
  apply slice_of_segments
  intro j H
  change j<86 at H
  by_cases h64:j<64
  · exact section_at cert597_0 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert597_64 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert597_75 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert597_79 (by omega) (by omega)
  exact section_at cert597_83 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
