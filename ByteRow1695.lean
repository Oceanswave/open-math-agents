import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_0:sectionPass 1695 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_64:sectionPass 1695 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_128:sectionPass 1695 128 6=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_134:sectionPass 1695 134 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_139:sectionPass 1695 139 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_144:sectionPass 1695 144 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_149:sectionPass 1695 149 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_154:sectionPass 1695 154 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_159:sectionPass 1695 159 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_164:sectionPass 1695 164 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_169:sectionPass 1695 169 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_174:sectionPass 1695 174 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_179:sectionPass 1695 179 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_184:sectionPass 1695 184 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_189:sectionPass 1695 189 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_194:sectionPass 1695 194 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_199:sectionPass 1695 199 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_204:sectionPass 1695 204 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1695_209:sectionPass 1695 209 34=true := by decide +kernel
theorem checkRow1695:slicePass sieveCap 1695=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1695_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1695_64 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1695_128 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1695_134 (by omega) (by omega)
  by_cases h144:j<144
  · exact section_at cert1695_139 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1695_144 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1695_149 (by omega) (by omega)
  by_cases h159:j<159
  · exact section_at cert1695_154 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1695_159 (by omega) (by omega)
  by_cases h169:j<169
  · exact section_at cert1695_164 (by omega) (by omega)
  by_cases h174:j<174
  · exact section_at cert1695_169 (by omega) (by omega)
  by_cases h179:j<179
  · exact section_at cert1695_174 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1695_179 (by omega) (by omega)
  by_cases h189:j<189
  · exact section_at cert1695_184 (by omega) (by omega)
  by_cases h194:j<194
  · exact section_at cert1695_189 (by omega) (by omega)
  by_cases h199:j<199
  · exact section_at cert1695_194 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1695_199 (by omega) (by omega)
  by_cases h209:j<209
  · exact section_at cert1695_204 (by omega) (by omega)
  exact section_at cert1695_209 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
