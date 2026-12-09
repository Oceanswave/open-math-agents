import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_0:sectionPass 598 0 63=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_63:sectionPass 598 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_66:sectionPass 598 66 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_69:sectionPass 598 69 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_72:sectionPass 598 72 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_75:sectionPass 598 75 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert598_78:sectionPass 598 78 8=true := by decide +kernel
theorem checkRow598:slicePass sieveCap 598=true:=by
  apply slice_of_segments
  intro j H
  change j<86 at H
  by_cases h63:j<63
  · exact section_at cert598_0 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert598_63 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert598_66 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert598_69 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert598_72 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert598_75 (by omega) (by omega)
  exact section_at cert598_78 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
