import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_0:sectionPass 606 0 9=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_9:sectionPass 606 9 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_13:sectionPass 606 13 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_17:sectionPass 606 17 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_21:sectionPass 606 21 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_25:sectionPass 606 25 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_29:sectionPass 606 29 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_33:sectionPass 606 33 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert606_37:sectionPass 606 37 50=true := by decide +kernel
theorem checkRow606:slicePass sieveCap 606=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h9:j<9
  · exact section_at cert606_0 (by omega) (by omega)
  by_cases h13:j<13
  · exact section_at cert606_9 (by omega) (by omega)
  by_cases h17:j<17
  · exact section_at cert606_13 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert606_17 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert606_21 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert606_25 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert606_29 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert606_33 (by omega) (by omega)
  exact section_at cert606_37 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
