import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_0:sectionPass 1718 0 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_3:sectionPass 1718 3 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_6:sectionPass 1718 6 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_9:sectionPass 1718 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_12:sectionPass 1718 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_15:sectionPass 1718 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_18:sectionPass 1718 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_21:sectionPass 1718 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_24:sectionPass 1718 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_27:sectionPass 1718 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_30:sectionPass 1718 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_33:sectionPass 1718 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_36:sectionPass 1718 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_39:sectionPass 1718 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_42:sectionPass 1718 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_45:sectionPass 1718 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_48:sectionPass 1718 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_51:sectionPass 1718 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_54:sectionPass 1718 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_57:sectionPass 1718 57 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_60:sectionPass 1718 60 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_63:sectionPass 1718 63 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_66:sectionPass 1718 66 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_130:sectionPass 1718 130 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1718_194:sectionPass 1718 194 52=true := by decide +kernel
theorem checkRow1718:slicePass sieveCap 1718=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h3:j<3
  · exact section_at cert1718_0 (by omega) (by omega)
  by_cases h6:j<6
  · exact section_at cert1718_3 (by omega) (by omega)
  by_cases h9:j<9
  · exact section_at cert1718_6 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1718_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1718_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert1718_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1718_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1718_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert1718_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1718_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1718_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1718_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert1718_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert1718_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1718_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1718_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1718_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1718_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1718_54 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1718_57 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1718_60 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1718_63 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1718_66 (by omega) (by omega)
  by_cases h194:j<194
  · exact section_at cert1718_130 (by omega) (by omega)
  exact section_at cert1718_194 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
