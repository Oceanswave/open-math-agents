import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_0:sectionPass 1705 0 50=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_50:sectionPass 1705 50 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_54:sectionPass 1705 54 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_58:sectionPass 1705 58 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_62:sectionPass 1705 62 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_66:sectionPass 1705 66 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_70:sectionPass 1705 70 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_74:sectionPass 1705 74 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_78:sectionPass 1705 78 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_82:sectionPass 1705 82 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_86:sectionPass 1705 86 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_90:sectionPass 1705 90 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_94:sectionPass 1705 94 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_98:sectionPass 1705 98 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_102:sectionPass 1705 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_106:sectionPass 1705 106 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_110:sectionPass 1705 110 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_114:sectionPass 1705 114 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_118:sectionPass 1705 118 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_122:sectionPass 1705 122 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_126:sectionPass 1705 126 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_130:sectionPass 1705 130 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_134:sectionPass 1705 134 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_138:sectionPass 1705 138 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_142:sectionPass 1705 142 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_146:sectionPass 1705 146 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_150:sectionPass 1705 150 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_154:sectionPass 1705 154 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_158:sectionPass 1705 158 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_162:sectionPass 1705 162 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_166:sectionPass 1705 166 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_170:sectionPass 1705 170 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_174:sectionPass 1705 174 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1705_238:sectionPass 1705 238 6=true := by decide +kernel
theorem checkRow1705:slicePass sieveCap 1705=true:=by
  apply slice_of_segments
  intro j H
  change j<244 at H
  by_cases h50:j<50
  · exact section_at cert1705_0 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1705_50 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1705_54 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1705_58 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1705_62 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1705_66 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1705_70 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1705_74 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1705_78 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1705_82 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1705_86 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1705_90 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1705_94 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1705_98 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1705_102 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1705_106 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1705_110 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1705_114 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1705_118 (by omega) (by omega)
  by_cases h126:j<126
  · exact section_at cert1705_122 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1705_126 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1705_130 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1705_134 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1705_138 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1705_142 (by omega) (by omega)
  by_cases h150:j<150
  · exact section_at cert1705_146 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1705_150 (by omega) (by omega)
  by_cases h158:j<158
  · exact section_at cert1705_154 (by omega) (by omega)
  by_cases h162:j<162
  · exact section_at cert1705_158 (by omega) (by omega)
  by_cases h166:j<166
  · exact section_at cert1705_162 (by omega) (by omega)
  by_cases h170:j<170
  · exact section_at cert1705_166 (by omega) (by omega)
  by_cases h174:j<174
  · exact section_at cert1705_170 (by omega) (by omega)
  by_cases h238:j<238
  · exact section_at cert1705_174 (by omega) (by omega)
  exact section_at cert1705_238 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
