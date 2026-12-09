import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_0:sectionPass 1723 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_3:sectionPass 1723 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_6:sectionPass 1723 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_9:sectionPass 1723 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_12:sectionPass 1723 12 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_76:sectionPass 1723 76 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_140:sectionPass 1723 140 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1723_204:sectionPass 1723 204 43=true := by decide +kernel
theorem checkRow1723:slicePass sieveCap 1723=true:=by
  apply slice_of_segments
  intro j H
  change j<247 at H
  by_cases h3:j<3
  · exact section_at cert1723_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert1723_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert1723_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1723_9 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1723_12 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1723_76 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1723_140 (by omega) (by omega)
  exact section_at cert1723_204 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
