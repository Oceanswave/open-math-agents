import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_0:sectionPass 1698 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_64:sectionPass 1698 64 36=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_100:sectionPass 1698 100 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_104:sectionPass 1698 104 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_108:sectionPass 1698 108 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_112:sectionPass 1698 112 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_116:sectionPass 1698 116 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_120:sectionPass 1698 120 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_124:sectionPass 1698 124 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_128:sectionPass 1698 128 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_132:sectionPass 1698 132 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_136:sectionPass 1698 136 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_140:sectionPass 1698 140 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_144:sectionPass 1698 144 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_148:sectionPass 1698 148 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_152:sectionPass 1698 152 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_156:sectionPass 1698 156 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_160:sectionPass 1698 160 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_164:sectionPass 1698 164 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_168:sectionPass 1698 168 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_172:sectionPass 1698 172 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_176:sectionPass 1698 176 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_180:sectionPass 1698 180 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_184:sectionPass 1698 184 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_188:sectionPass 1698 188 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_192:sectionPass 1698 192 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_196:sectionPass 1698 196 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1698_200:sectionPass 1698 200 43=true := by decide +kernel
theorem checkRow1698:slicePass sieveCap 1698=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1698_0 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1698_64 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1698_100 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1698_104 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert1698_108 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1698_112 (by omega) (by omega)
  by_cases h120:j<120
  · exact section_at cert1698_116 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1698_120 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1698_124 (by omega) (by omega)
  by_cases h132:j<132
  · exact section_at cert1698_128 (by omega) (by omega)
  by_cases h136:j<136
  · exact section_at cert1698_132 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1698_136 (by omega) (by omega)
  by_cases h144:j<144
  · exact section_at cert1698_140 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1698_144 (by omega) (by omega)
  by_cases h152:j<152
  · exact section_at cert1698_148 (by omega) (by omega)
  by_cases h156:j<156
  · exact section_at cert1698_152 (by omega) (by omega)
  by_cases h160:j<160
  · exact section_at cert1698_156 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1698_160 (by omega) (by omega)
  by_cases h168:j<168
  · exact section_at cert1698_164 (by omega) (by omega)
  by_cases h172:j<172
  · exact section_at cert1698_168 (by omega) (by omega)
  by_cases h176:j<176
  · exact section_at cert1698_172 (by omega) (by omega)
  by_cases h180:j<180
  · exact section_at cert1698_176 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1698_180 (by omega) (by omega)
  by_cases h188:j<188
  · exact section_at cert1698_184 (by omega) (by omega)
  by_cases h192:j<192
  · exact section_at cert1698_188 (by omega) (by omega)
  by_cases h196:j<196
  · exact section_at cert1698_192 (by omega) (by omega)
  by_cases h200:j<200
  · exact section_at cert1698_196 (by omega) (by omega)
  exact section_at cert1698_200 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
