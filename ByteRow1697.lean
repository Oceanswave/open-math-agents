import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_0:sectionPass 1697 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_64:sectionPass 1697 64 46=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_110:sectionPass 1697 110 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_113:sectionPass 1697 113 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_116:sectionPass 1697 116 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_119:sectionPass 1697 119 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_122:sectionPass 1697 122 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_125:sectionPass 1697 125 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_128:sectionPass 1697 128 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_131:sectionPass 1697 131 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_134:sectionPass 1697 134 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_137:sectionPass 1697 137 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_140:sectionPass 1697 140 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_143:sectionPass 1697 143 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_146:sectionPass 1697 146 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_149:sectionPass 1697 149 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_152:sectionPass 1697 152 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_155:sectionPass 1697 155 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_158:sectionPass 1697 158 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_161:sectionPass 1697 161 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_164:sectionPass 1697 164 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_167:sectionPass 1697 167 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_170:sectionPass 1697 170 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_173:sectionPass 1697 173 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_176:sectionPass 1697 176 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_179:sectionPass 1697 179 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_182:sectionPass 1697 182 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_185:sectionPass 1697 185 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_188:sectionPass 1697 188 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_191:sectionPass 1697 191 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_194:sectionPass 1697 194 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_197:sectionPass 1697 197 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_200:sectionPass 1697 200 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_203:sectionPass 1697 203 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1697_206:sectionPass 1697 206 37=true := by decide +kernel
theorem checkRow1697:slicePass sieveCap 1697=true:=by
  apply slice_of_segments
  intro j H
  change j<243 at H
  by_cases h64:j<64
  · exact section_at cert1697_0 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1697_64 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1697_110 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1697_113 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1697_116 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1697_119 (by omega) (by omega)
  by_cases h125:j<125
  · exact section_at cert1697_122 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1697_125 (by omega) (by omega)
  by_cases h131:j<131
  · exact section_at cert1697_128 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1697_131 (by omega) (by omega)
  by_cases h137:j<137
  · exact section_at cert1697_134 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1697_137 (by omega) (by omega)
  by_cases h143:j<143
  · exact section_at cert1697_140 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1697_143 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1697_146 (by omega) (by omega)
  by_cases h152:j<152
  · exact section_at cert1697_149 (by omega) (by omega)
  by_cases h155:j<155
  · exact section_at cert1697_152 (by omega) (by omega)
  by_cases h158:j<158
  · exact section_at cert1697_155 (by omega) (by omega)
  by_cases h161:j<161
  · exact section_at cert1697_158 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1697_161 (by omega) (by omega)
  by_cases h167:j<167
  · exact section_at cert1697_164 (by omega) (by omega)
  by_cases h170:j<170
  · exact section_at cert1697_167 (by omega) (by omega)
  by_cases h173:j<173
  · exact section_at cert1697_170 (by omega) (by omega)
  by_cases h176:j<176
  · exact section_at cert1697_173 (by omega) (by omega)
  by_cases h179:j<179
  · exact section_at cert1697_176 (by omega) (by omega)
  by_cases h182:j<182
  · exact section_at cert1697_179 (by omega) (by omega)
  by_cases h185:j<185
  · exact section_at cert1697_182 (by omega) (by omega)
  by_cases h188:j<188
  · exact section_at cert1697_185 (by omega) (by omega)
  by_cases h191:j<191
  · exact section_at cert1697_188 (by omega) (by omega)
  by_cases h194:j<194
  · exact section_at cert1697_191 (by omega) (by omega)
  by_cases h197:j<197
  · exact section_at cert1697_194 (by omega) (by omega)
  by_cases h200:j<200
  · exact section_at cert1697_197 (by omega) (by omega)
  by_cases h203:j<203
  · exact section_at cert1697_200 (by omega) (by omega)
  by_cases h206:j<206
  · exact section_at cert1697_203 (by omega) (by omega)
  exact section_at cert1697_206 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
