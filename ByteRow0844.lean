import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_0:sectionPass 844 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_64:sectionPass 844 64 43=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_107:sectionPass 844 107 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_110:sectionPass 844 110 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_113:sectionPass 844 113 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_116:sectionPass 844 116 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert844_119:sectionPass 844 119 2=true := by decide +kernel
theorem checkRow844:slicePass sieveCap 844=true:=by
  apply slice_of_segments
  intro j H
  change j<121 at H
  by_cases h64:j<64
  · exact section_at cert844_0 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert844_64 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert844_107 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert844_110 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert844_113 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert844_116 (by omega) (by omega)
  exact section_at cert844_119 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
