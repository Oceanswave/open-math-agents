import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_0:sectionPass 1195 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_64:sectionPass 1195 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_128:sectionPass 1195 128 6=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_134:sectionPass 1195 134 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_138:sectionPass 1195 138 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_142:sectionPass 1195 142 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_146:sectionPass 1195 146 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_150:sectionPass 1195 150 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_154:sectionPass 1195 154 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_158:sectionPass 1195 158 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1195_162:sectionPass 1195 162 9=true := by decide +kernel
theorem checkRow1195:slicePass sieveCap 1195=true:=by
  apply slice_of_segments
  intro j H
  change j<171 at H
  by_cases h64:j<64
  · exact section_at cert1195_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1195_64 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1195_128 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1195_134 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1195_138 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1195_142 (by omega) (by omega)
  by_cases h150:j<150
  · exact section_at cert1195_146 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1195_150 (by omega) (by omega)
  by_cases h158:j<158
  · exact section_at cert1195_154 (by omega) (by omega)
  by_cases h162:j<162
  · exact section_at cert1195_158 (by omega) (by omega)
  exact section_at cert1195_162 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
