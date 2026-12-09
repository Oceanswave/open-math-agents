import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_0:sectionPass 1194 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_64:sectionPass 1194 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_128:sectionPass 1194 128 18=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_146:sectionPass 1194 146 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_150:sectionPass 1194 150 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_154:sectionPass 1194 154 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_158:sectionPass 1194 158 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_162:sectionPass 1194 162 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1194_166:sectionPass 1194 166 5=true := by decide +kernel
theorem checkRow1194:slicePass sieveCap 1194=true:=by
  apply slice_of_segments
  intro j H
  change j<171 at H
  by_cases h64:j<64
  · exact section_at cert1194_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1194_64 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1194_128 (by omega) (by omega)
  by_cases h150:j<150
  · exact section_at cert1194_146 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1194_150 (by omega) (by omega)
  by_cases h158:j<158
  · exact section_at cert1194_154 (by omega) (by omega)
  by_cases h162:j<162
  · exact section_at cert1194_158 (by omega) (by omega)
  by_cases h166:j<166
  · exact section_at cert1194_162 (by omega) (by omega)
  exact section_at cert1194_166 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
