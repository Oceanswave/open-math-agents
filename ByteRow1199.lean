import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_0:sectionPass 1199 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_64:sectionPass 1199 64 25=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_89:sectionPass 1199 89 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_92:sectionPass 1199 92 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_95:sectionPass 1199 95 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_98:sectionPass 1199 98 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_101:sectionPass 1199 101 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_104:sectionPass 1199 104 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_107:sectionPass 1199 107 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_110:sectionPass 1199 110 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_113:sectionPass 1199 113 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_116:sectionPass 1199 116 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_119:sectionPass 1199 119 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_122:sectionPass 1199 122 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_125:sectionPass 1199 125 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_128:sectionPass 1199 128 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_131:sectionPass 1199 131 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_134:sectionPass 1199 134 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_137:sectionPass 1199 137 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_140:sectionPass 1199 140 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_143:sectionPass 1199 143 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_146:sectionPass 1199 146 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1199_149:sectionPass 1199 149 23=true := by decide +kernel
theorem checkRow1199:slicePass sieveCap 1199=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h64:j<64
  · exact section_at cert1199_0 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1199_64 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert1199_89 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1199_92 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1199_95 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert1199_98 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1199_101 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert1199_104 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1199_107 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1199_110 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1199_113 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1199_116 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1199_119 (by omega) (by omega)
  by_cases h125:j<125
  · exact section_at cert1199_122 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1199_125 (by omega) (by omega)
  by_cases h131:j<131
  · exact section_at cert1199_128 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1199_131 (by omega) (by omega)
  by_cases h137:j<137
  · exact section_at cert1199_134 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1199_137 (by omega) (by omega)
  by_cases h143:j<143
  · exact section_at cert1199_140 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1199_143 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1199_146 (by omega) (by omega)
  exact section_at cert1199_149 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
