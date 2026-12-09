import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_0:sectionPass 1196 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_64:sectionPass 1196 64 59=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_123:sectionPass 1196 123 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_126:sectionPass 1196 126 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_129:sectionPass 1196 129 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_132:sectionPass 1196 132 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_135:sectionPass 1196 135 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_138:sectionPass 1196 138 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_141:sectionPass 1196 141 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_144:sectionPass 1196 144 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_147:sectionPass 1196 147 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_150:sectionPass 1196 150 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_153:sectionPass 1196 153 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_156:sectionPass 1196 156 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1196_159:sectionPass 1196 159 12=true := by decide +kernel
theorem checkRow1196:slicePass sieveCap 1196=true:=by
  apply slice_of_segments
  intro j H
  change j<171 at H
  by_cases h64:j<64
  · exact section_at cert1196_0 (by omega) (by omega)
  by_cases h123:j<123
  · exact section_at cert1196_64 (by omega) (by omega)
  by_cases h126:j<126
  · exact section_at cert1196_123 (by omega) (by omega)
  by_cases h129:j<129
  · exact section_at cert1196_126 (by omega) (by omega)
  by_cases h132:j<132
  · exact section_at cert1196_129 (by omega) (by omega)
  by_cases h135:j<135
  · exact section_at cert1196_132 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1196_135 (by omega) (by omega)
  by_cases h141:j<141
  · exact section_at cert1196_138 (by omega) (by omega)
  by_cases h144:j<144
  · exact section_at cert1196_141 (by omega) (by omega)
  by_cases h147:j<147
  · exact section_at cert1196_144 (by omega) (by omega)
  by_cases h150:j<150
  · exact section_at cert1196_147 (by omega) (by omega)
  by_cases h153:j<153
  · exact section_at cert1196_150 (by omega) (by omega)
  by_cases h156:j<156
  · exact section_at cert1196_153 (by omega) (by omega)
  by_cases h159:j<159
  · exact section_at cert1196_156 (by omega) (by omega)
  exact section_at cert1196_159 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
