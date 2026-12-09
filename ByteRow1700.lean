import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_0:sectionPass 1700 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_64:sectionPass 1700 64 13=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_77:sectionPass 1700 77 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_81:sectionPass 1700 81 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_85:sectionPass 1700 85 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_89:sectionPass 1700 89 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_93:sectionPass 1700 93 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_97:sectionPass 1700 97 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_101:sectionPass 1700 101 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_105:sectionPass 1700 105 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_109:sectionPass 1700 109 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_113:sectionPass 1700 113 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_117:sectionPass 1700 117 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_121:sectionPass 1700 121 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_125:sectionPass 1700 125 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_129:sectionPass 1700 129 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_133:sectionPass 1700 133 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_137:sectionPass 1700 137 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_141:sectionPass 1700 141 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_145:sectionPass 1700 145 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_149:sectionPass 1700 149 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_153:sectionPass 1700 153 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_157:sectionPass 1700 157 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_161:sectionPass 1700 161 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_165:sectionPass 1700 165 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_169:sectionPass 1700 169 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_173:sectionPass 1700 173 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_177:sectionPass 1700 177 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_181:sectionPass 1700 181 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_185:sectionPass 1700 185 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_189:sectionPass 1700 189 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1700_193:sectionPass 1700 193 51=true := by decide +kernel
theorem checkRow1700:slicePass sieveCap 1700=true:=by
  apply slice_of_segments
  intro j H
  change j<244 at H
  by_cases h64:j<64
  · exact section_at cert1700_0 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert1700_64 (by omega) (by omega)
  by_cases h81:j<81
  · exact section_at cert1700_77 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1700_81 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1700_85 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1700_89 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert1700_93 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert1700_97 (by omega) (by omega)
  by_cases h105:j<105
  · exact section_at cert1700_101 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1700_105 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1700_109 (by omega) (by omega)
  by_cases h117:j<117
  · exact section_at cert1700_113 (by omega) (by omega)
  by_cases h121:j<121
  · exact section_at cert1700_117 (by omega) (by omega)
  by_cases h125:j<125
  · exact section_at cert1700_121 (by omega) (by omega)
  by_cases h129:j<129
  · exact section_at cert1700_125 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1700_129 (by omega) (by omega)
  by_cases h137:j<137
  · exact section_at cert1700_133 (by omega) (by omega)
  by_cases h141:j<141
  · exact section_at cert1700_137 (by omega) (by omega)
  by_cases h145:j<145
  · exact section_at cert1700_141 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1700_145 (by omega) (by omega)
  by_cases h153:j<153
  · exact section_at cert1700_149 (by omega) (by omega)
  by_cases h157:j<157
  · exact section_at cert1700_153 (by omega) (by omega)
  by_cases h161:j<161
  · exact section_at cert1700_157 (by omega) (by omega)
  by_cases h165:j<165
  · exact section_at cert1700_161 (by omega) (by omega)
  by_cases h169:j<169
  · exact section_at cert1700_165 (by omega) (by omega)
  by_cases h173:j<173
  · exact section_at cert1700_169 (by omega) (by omega)
  by_cases h177:j<177
  · exact section_at cert1700_173 (by omega) (by omega)
  by_cases h181:j<181
  · exact section_at cert1700_177 (by omega) (by omega)
  by_cases h185:j<185
  · exact section_at cert1700_181 (by omega) (by omega)
  by_cases h189:j<189
  · exact section_at cert1700_185 (by omega) (by omega)
  by_cases h193:j<193
  · exact section_at cert1700_189 (by omega) (by omega)
  exact section_at cert1700_193 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
