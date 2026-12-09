import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_0:sectionPass 602 0 23=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_23:sectionPass 602 23 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_27:sectionPass 602 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_30:sectionPass 602 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_33:sectionPass 602 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_36:sectionPass 602 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_39:sectionPass 602 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_42:sectionPass 602 42 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_46:sectionPass 602 46 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_49:sectionPass 602 49 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_52:sectionPass 602 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_55:sectionPass 602 55 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_58:sectionPass 602 58 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_62:sectionPass 602 62 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert602_66:sectionPass 602 66 21=true := by decide +kernel
theorem checkRow602:slicePass sieveCap 602=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h23:j<23
  · exact section_at cert602_0 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert602_23 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert602_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert602_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert602_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert602_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert602_39 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert602_42 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert602_46 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert602_49 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert602_52 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert602_55 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert602_58 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert602_62 (by omega) (by omega)
  exact section_at cert602_66 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
