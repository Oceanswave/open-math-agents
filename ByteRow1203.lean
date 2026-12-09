import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_0:sectionPass 1203 0 46=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_46:sectionPass 1203 46 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_50:sectionPass 1203 50 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_54:sectionPass 1203 54 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_58:sectionPass 1203 58 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_62:sectionPass 1203 62 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_66:sectionPass 1203 66 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_70:sectionPass 1203 70 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_74:sectionPass 1203 74 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_78:sectionPass 1203 78 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_82:sectionPass 1203 82 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_86:sectionPass 1203 86 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_90:sectionPass 1203 90 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_94:sectionPass 1203 94 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_98:sectionPass 1203 98 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_102:sectionPass 1203 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_106:sectionPass 1203 106 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_110:sectionPass 1203 110 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_114:sectionPass 1203 114 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_118:sectionPass 1203 118 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_122:sectionPass 1203 122 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_126:sectionPass 1203 126 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_130:sectionPass 1203 130 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1203_134:sectionPass 1203 134 38=true := by decide +kernel
theorem checkRow1203:slicePass sieveCap 1203=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h46:j<46
  · exact section_at cert1203_0 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert1203_46 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1203_50 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1203_54 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1203_58 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1203_62 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1203_66 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1203_70 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1203_74 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1203_78 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1203_82 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1203_86 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1203_90 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1203_94 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1203_98 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1203_102 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1203_106 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1203_110 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1203_114 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1203_118 (by omega) (by omega)
  by_cases h126:j<126
  · exact section_at cert1203_122 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1203_126 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1203_130 (by omega) (by omega)
  exact section_at cert1203_134 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
