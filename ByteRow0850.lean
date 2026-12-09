import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_0:sectionPass 850 0 41=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_41:sectionPass 850 41 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_45:sectionPass 850 45 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_49:sectionPass 850 49 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_53:sectionPass 850 53 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_57:sectionPass 850 57 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_61:sectionPass 850 61 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_65:sectionPass 850 65 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_69:sectionPass 850 69 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_73:sectionPass 850 73 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_77:sectionPass 850 77 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_81:sectionPass 850 81 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_85:sectionPass 850 85 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_89:sectionPass 850 89 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_93:sectionPass 850 93 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert850_97:sectionPass 850 97 25=true := by decide +kernel
theorem checkRow850:slicePass sieveCap 850=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h41:j<41
  · exact section_at cert850_0 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert850_41 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert850_45 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert850_49 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert850_53 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert850_57 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert850_61 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert850_65 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert850_69 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert850_73 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert850_77 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert850_81 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert850_85 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert850_89 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert850_93 (by omega) (by omega)
  exact section_at cert850_97 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
