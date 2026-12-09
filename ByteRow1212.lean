import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_0:sectionPass 1212 0 13=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_13:sectionPass 1212 13 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_17:sectionPass 1212 17 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_21:sectionPass 1212 21 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_25:sectionPass 1212 25 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_29:sectionPass 1212 29 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_33:sectionPass 1212 33 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_37:sectionPass 1212 37 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_41:sectionPass 1212 41 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_45:sectionPass 1212 45 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_49:sectionPass 1212 49 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_53:sectionPass 1212 53 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_57:sectionPass 1212 57 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_61:sectionPass 1212 61 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_65:sectionPass 1212 65 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_69:sectionPass 1212 69 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_73:sectionPass 1212 73 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_77:sectionPass 1212 77 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1212_141:sectionPass 1212 141 33=true := by decide +kernel
theorem checkRow1212:slicePass sieveCap 1212=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h13:j<13
  · exact section_at cert1212_0 (by omega) (by omega)
  by_cases h17:j<17
  · exact section_at cert1212_13 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert1212_17 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1212_21 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert1212_25 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert1212_29 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1212_33 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert1212_37 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1212_41 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1212_45 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert1212_49 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1212_53 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert1212_57 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1212_61 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1212_65 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1212_69 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert1212_73 (by omega) (by omega)
  by_cases h141:j<141
  · exact section_at cert1212_77 (by omega) (by omega)
  exact section_at cert1212_141 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
