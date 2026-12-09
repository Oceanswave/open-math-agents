import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_0:sectionPass 852 0 29=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_29:sectionPass 852 29 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_33:sectionPass 852 33 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_37:sectionPass 852 37 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_41:sectionPass 852 41 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_45:sectionPass 852 45 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_49:sectionPass 852 49 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_53:sectionPass 852 53 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_57:sectionPass 852 57 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_61:sectionPass 852 61 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_65:sectionPass 852 65 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_69:sectionPass 852 69 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_73:sectionPass 852 73 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_77:sectionPass 852 77 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_81:sectionPass 852 81 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_85:sectionPass 852 85 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert852_89:sectionPass 852 89 33=true := by decide +kernel
theorem checkRow852:slicePass sieveCap 852=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h29:j<29
  · exact section_at cert852_0 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert852_29 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert852_33 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert852_37 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert852_41 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert852_45 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert852_49 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert852_53 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert852_57 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert852_61 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert852_65 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert852_69 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert852_73 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert852_77 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert852_81 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert852_85 (by omega) (by omega)
  exact section_at cert852_89 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
