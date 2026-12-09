import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_0:sectionPass 860 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_4:sectionPass 860 4 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_8:sectionPass 860 8 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_12:sectionPass 860 12 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_16:sectionPass 860 16 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_20:sectionPass 860 20 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert860_84:sectionPass 860 84 39=true := by decide +kernel
theorem checkRow860:slicePass sieveCap 860=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h4:j<4
  · exact section_at cert860_0 (by omega) (by omega)
  by_cases h8:j<8
  · exact section_at cert860_4 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert860_8 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert860_12 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert860_16 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert860_20 (by omega) (by omega)
  exact section_at cert860_84 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
