import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_0:sectionPass 1715 0 13=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_13:sectionPass 1715 13 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_17:sectionPass 1715 17 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_21:sectionPass 1715 21 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_25:sectionPass 1715 25 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_29:sectionPass 1715 29 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_33:sectionPass 1715 33 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_37:sectionPass 1715 37 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_41:sectionPass 1715 41 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_45:sectionPass 1715 45 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_49:sectionPass 1715 49 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_53:sectionPass 1715 53 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_57:sectionPass 1715 57 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_61:sectionPass 1715 61 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_65:sectionPass 1715 65 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_69:sectionPass 1715 69 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_73:sectionPass 1715 73 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_77:sectionPass 1715 77 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_81:sectionPass 1715 81 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_85:sectionPass 1715 85 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_89:sectionPass 1715 89 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_93:sectionPass 1715 93 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_97:sectionPass 1715 97 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_161:sectionPass 1715 161 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1715_225:sectionPass 1715 225 21=true := by decide +kernel
theorem checkRow1715:slicePass sieveCap 1715=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h13:j<13
  · exact section_at cert1715_0 (by omega) (by omega)
  by_cases h17:j<17
  · exact section_at cert1715_13 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1715_17 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1715_21 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert1715_25 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1715_29 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1715_33 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert1715_37 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1715_41 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1715_45 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert1715_49 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1715_53 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert1715_57 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1715_61 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1715_65 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1715_69 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert1715_73 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert1715_77 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1715_81 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1715_85 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1715_89 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert1715_93 (by omega) (by omega)
  by_cases h161:j<161
  · exact section_at cert1715_97 (by omega) (by omega)
  by_cases h225:j<225
  · exact section_at cert1715_161 (by omega) (by omega)
  exact section_at cert1715_225 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
