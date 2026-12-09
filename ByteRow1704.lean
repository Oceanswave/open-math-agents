import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_0:sectionPass 1704 0 54=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_54:sectionPass 1704 54 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_58:sectionPass 1704 58 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_62:sectionPass 1704 62 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_66:sectionPass 1704 66 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_70:sectionPass 1704 70 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_74:sectionPass 1704 74 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_78:sectionPass 1704 78 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_82:sectionPass 1704 82 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_86:sectionPass 1704 86 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_90:sectionPass 1704 90 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_94:sectionPass 1704 94 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_98:sectionPass 1704 98 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_102:sectionPass 1704 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_106:sectionPass 1704 106 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_110:sectionPass 1704 110 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_114:sectionPass 1704 114 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_118:sectionPass 1704 118 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_122:sectionPass 1704 122 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_126:sectionPass 1704 126 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_130:sectionPass 1704 130 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_134:sectionPass 1704 134 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_138:sectionPass 1704 138 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_142:sectionPass 1704 142 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_146:sectionPass 1704 146 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_150:sectionPass 1704 150 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_154:sectionPass 1704 154 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_158:sectionPass 1704 158 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_162:sectionPass 1704 162 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_166:sectionPass 1704 166 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_170:sectionPass 1704 170 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_174:sectionPass 1704 174 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_178:sectionPass 1704 178 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1704_242:sectionPass 1704 242 2=true := by decide +kernel
theorem checkRow1704:slicePass sieveCap 1704=true:=by
  apply slice_of_segments
  intro j H
  change j<244 at H
  by_cases h54:j<54
  · exact section_at cert1704_0 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1704_54 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1704_58 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1704_62 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1704_66 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1704_70 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1704_74 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1704_78 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1704_82 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1704_86 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1704_90 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1704_94 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1704_98 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1704_102 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1704_106 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1704_110 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1704_114 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1704_118 (by omega) (by omega)
  by_cases h126:j<126
  · exact section_at cert1704_122 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1704_126 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1704_130 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1704_134 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1704_138 (by omega) (by omega)
  by_cases h146:j<146
  · exact section_at cert1704_142 (by omega) (by omega)
  by_cases h150:j<150
  · exact section_at cert1704_146 (by omega) (by omega)
  by_cases h154:j<154
  · exact section_at cert1704_150 (by omega) (by omega)
  by_cases h158:j<158
  · exact section_at cert1704_154 (by omega) (by omega)
  by_cases h162:j<162
  · exact section_at cert1704_158 (by omega) (by omega)
  by_cases h166:j<166
  · exact section_at cert1704_162 (by omega) (by omega)
  by_cases h170:j<170
  · exact section_at cert1704_166 (by omega) (by omega)
  by_cases h174:j<174
  · exact section_at cert1704_170 (by omega) (by omega)
  by_cases h178:j<178
  · exact section_at cert1704_174 (by omega) (by omega)
  by_cases h242:j<242
  · exact section_at cert1704_178 (by omega) (by omega)
  exact section_at cert1704_242 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
