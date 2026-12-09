import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert609_0:sectionPass 609 0 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert609_5:sectionPass 609 5 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert609_69:sectionPass 609 69 19=true := by decide +kernel
theorem checkRow609:slicePass sieveCap 609=true:=by
  apply slice_of_segments
  intro j H
  change j<88 at H
  by_cases h5:j<5
  · exact section_at cert609_0 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert609_5 (by omega) (by omega)
  exact section_at cert609_69 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
