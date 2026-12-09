import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_0:sectionPass 846 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_64:sectionPass 846 64 21=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_85:sectionPass 846 85 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_89:sectionPass 846 89 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_93:sectionPass 846 93 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_97:sectionPass 846 97 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_101:sectionPass 846 101 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_105:sectionPass 846 105 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert846_109:sectionPass 846 109 12=true := by decide +kernel
theorem checkRow846:slicePass sieveCap 846=true:=by
  apply slice_of_segments
  intro j H
  change j<121 at H
  by_cases h64:j<64
  · exact section_at cert846_0 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert846_64 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert846_85 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert846_89 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert846_93 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert846_97 (by omega) (by omega)
  by_cases h105:j<105
  · exact section_at cert846_101 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert846_105 (by omega) (by omega)
  exact section_at cert846_109 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
