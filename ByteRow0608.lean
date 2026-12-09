import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_0:sectionPass 608 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_3:sectionPass 608 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_6:sectionPass 608 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_9:sectionPass 608 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_12:sectionPass 608 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_15:sectionPass 608 15 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert608_79:sectionPass 608 79 8=true := by decide +kernel
theorem checkRow608:slicePass sieveCap 608=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h3:j<3
  · exact section_at cert608_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert608_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert608_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert608_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert608_12 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert608_15 (by omega) (by omega)
  exact section_at cert608_79 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
