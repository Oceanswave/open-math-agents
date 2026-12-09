import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_0:sectionPass 607 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_4:sectionPass 607 4 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_7:sectionPass 607 7 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_10:sectionPass 607 10 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_13:sectionPass 607 13 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_16:sectionPass 607 16 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_19:sectionPass 607 19 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_22:sectionPass 607 22 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_25:sectionPass 607 25 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert607_28:sectionPass 607 28 59=true := by decide +kernel
theorem checkRow607:slicePass sieveCap 607=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h4:j<4
  · exact section_at cert607_0 (by omega) (by omega)
  by_cases h7:j<7
  · exact section_at cert607_4 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert607_7 (by omega) (by omega)
  by_cases h13:j<13
  · exact section_at cert607_10 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert607_13 (by omega) (by omega)
  by_cases h19:j<19
  · exact section_at cert607_16 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert607_19 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert607_22 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert607_25 (by omega) (by omega)
  exact section_at cert607_28 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
