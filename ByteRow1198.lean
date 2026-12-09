import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_0:sectionPass 1198 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_64:sectionPass 1198 64 36=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_100:sectionPass 1198 100 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_103:sectionPass 1198 103 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_106:sectionPass 1198 106 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_109:sectionPass 1198 109 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_112:sectionPass 1198 112 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_115:sectionPass 1198 115 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_118:sectionPass 1198 118 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_121:sectionPass 1198 121 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_124:sectionPass 1198 124 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_127:sectionPass 1198 127 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_130:sectionPass 1198 130 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_133:sectionPass 1198 133 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_136:sectionPass 1198 136 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_139:sectionPass 1198 139 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_142:sectionPass 1198 142 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_145:sectionPass 1198 145 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_148:sectionPass 1198 148 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1198_151:sectionPass 1198 151 21=true := by decide +kernel
theorem checkRow1198:slicePass sieveCap 1198=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h64:j<64
  · exact section_at cert1198_0 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1198_64 (by omega) (by omega)
  by_cases h103:j<103
  · exact section_at cert1198_100 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1198_103 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1198_106 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert1198_109 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1198_112 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1198_115 (by omega) (by omega)
  by_cases h121:j<121
  · exact section_at cert1198_118 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1198_121 (by omega) (by omega)
  by_cases h127:j<127
  · exact section_at cert1198_124 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1198_127 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1198_130 (by omega) (by omega)
  by_cases h136:j<136
  · exact section_at cert1198_133 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1198_136 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1198_139 (by omega) (by omega)
  by_cases h145:j<145
  · exact section_at cert1198_142 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1198_145 (by omega) (by omega)
  by_cases h151:j<151
  · exact section_at cert1198_148 (by omega) (by omega)
  exact section_at cert1198_151 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
