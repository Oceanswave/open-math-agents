import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_0:sectionPass 1694 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_64:sectionPass 1694 64 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_128:sectionPass 1694 128 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_144:sectionPass 1694 144 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_148:sectionPass 1694 148 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_152:sectionPass 1694 152 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_156:sectionPass 1694 156 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_160:sectionPass 1694 160 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_164:sectionPass 1694 164 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_168:sectionPass 1694 168 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_172:sectionPass 1694 172 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_176:sectionPass 1694 176 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_180:sectionPass 1694 180 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_184:sectionPass 1694 184 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_188:sectionPass 1694 188 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_192:sectionPass 1694 192 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_196:sectionPass 1694 196 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_200:sectionPass 1694 200 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_204:sectionPass 1694 204 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_208:sectionPass 1694 208 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_212:sectionPass 1694 212 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1694_216:sectionPass 1694 216 27=true := by decide +kernel
theorem checkRow1694:slicePass sieveCap 1694=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1694_0 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1694_64 (by omega) (by omega)
  by_cases h144:j<144
  · exact section_at cert1694_128 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1694_144 (by omega) (by omega)
  by_cases h152:j<152
  · exact section_at cert1694_148 (by omega) (by omega)
  by_cases h156:j<156
  · exact section_at cert1694_152 (by omega) (by omega)
  by_cases h160:j<160
  · exact section_at cert1694_156 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1694_160 (by omega) (by omega)
  by_cases h168:j<168
  · exact section_at cert1694_164 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1694_168 (by omega) (by omega)
  by_cases h176:j<176
  · exact section_at cert1694_172 (by omega) (by omega)
  by_cases h180:j<180
  · exact section_at cert1694_176 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1694_180 (by omega) (by omega)
  by_cases h188:j<188
  · exact section_at cert1694_184 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1694_188 (by omega) (by omega)
  by_cases h196:j<196
  · exact section_at cert1694_192 (by omega) (by omega)
  by_cases h200:j<200
  · exact section_at cert1694_196 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1694_200 (by omega) (by omega)
  by_cases h208:j<208
  · exact section_at cert1694_204 (by omega) (by omega)
  by_cases h212:j<212
  · exact section_at cert1694_208 (by omega) (by omega)
  by_cases h216:j<216
  · exact section_at cert1694_212 (by omega) (by omega)
  exact section_at cert1694_216 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
