import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_0:sectionPass 1193 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_64:sectionPass 1193 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_128:sectionPass 1193 128 28=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_156:sectionPass 1193 156 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_159:sectionPass 1193 159 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_162:sectionPass 1193 162 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_165:sectionPass 1193 165 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1193_168:sectionPass 1193 168 3=true := by decide +kernel
theorem checkRow1193:slicePass sieveCap 1193=true:=by
  apply slice_of_segments
  intro j H
  change j<171 at H
  by_cases h64:j<64
  · exact section_at cert1193_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1193_64 (by omega) (by omega)
  by_cases h156:j<156
  · exact section_at cert1193_128 (by omega) (by omega)
  by_cases h159:j<159
  · exact section_at cert1193_156 (by omega) (by omega)
  by_cases h162:j<162
  · exact section_at cert1193_159 (by omega) (by omega)
  by_cases h165:j<165
  · exact section_at cert1193_162 (by omega) (by omega)
  by_cases h168:j<168
  · exact section_at cert1193_165 (by omega) (by omega)
  exact section_at cert1193_168 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
