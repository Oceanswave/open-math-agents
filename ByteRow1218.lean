import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1218_0:sectionPass 1218 0 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1218_5:sectionPass 1218 5 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1218_10:sectionPass 1218 10 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1218_74:sectionPass 1218 74 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1218_138:sectionPass 1218 138 37=true := by decide +kernel
theorem checkRow1218:slicePass sieveCap 1218=true:=by
  apply slice_of_segments
  intro j H
  change j<175 at H
  by_cases h5:j<5
  · exact section_at cert1218_0 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert1218_5 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1218_10 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1218_74 (by omega) (by omega)
  exact section_at cert1218_138 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
