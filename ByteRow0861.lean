import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert861_0:sectionPass 861 0 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert861_5:sectionPass 861 5 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert861_10:sectionPass 861 10 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert861_74:sectionPass 861 74 50=true := by decide +kernel
theorem checkRow861:slicePass sieveCap 861=true:=by
  apply slice_of_segments
  intro j H
  change j<124 at H
  by_cases h5:j<5
  · exact section_at cert861_0 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert861_5 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert861_10 (by omega) (by omega)
  exact section_at cert861_74 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
