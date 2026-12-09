import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_0:sectionPass 1197 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_64:sectionPass 1197 64 49=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_113:sectionPass 1197 113 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_118:sectionPass 1197 118 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_123:sectionPass 1197 123 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_128:sectionPass 1197 128 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_133:sectionPass 1197 133 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_138:sectionPass 1197 138 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_143:sectionPass 1197 143 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_148:sectionPass 1197 148 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1197_153:sectionPass 1197 153 19=true := by decide +kernel
theorem checkRow1197:slicePass sieveCap 1197=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h64:j<64
  · exact section_at cert1197_0 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1197_64 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1197_113 (by omega) (by omega)
  by_cases h123:j<123
  · exact section_at cert1197_118 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1197_123 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1197_128 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1197_133 (by omega) (by omega)
  by_cases h143:j<143
  · exact section_at cert1197_138 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1197_143 (by omega) (by omega)
  by_cases h153:j<153
  · exact section_at cert1197_148 (by omega) (by omega)
  exact section_at cert1197_153 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
