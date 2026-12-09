import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_0:sectionPass 1205 0 38=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_38:sectionPass 1205 38 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_42:sectionPass 1205 42 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_46:sectionPass 1205 46 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_50:sectionPass 1205 50 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_54:sectionPass 1205 54 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_58:sectionPass 1205 58 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_62:sectionPass 1205 62 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_66:sectionPass 1205 66 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_70:sectionPass 1205 70 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_74:sectionPass 1205 74 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_78:sectionPass 1205 78 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_82:sectionPass 1205 82 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_86:sectionPass 1205 86 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_90:sectionPass 1205 90 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_94:sectionPass 1205 94 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_98:sectionPass 1205 98 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_102:sectionPass 1205 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_106:sectionPass 1205 106 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_110:sectionPass 1205 110 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_114:sectionPass 1205 114 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_118:sectionPass 1205 118 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_122:sectionPass 1205 122 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1205_126:sectionPass 1205 126 47=true := by decide +kernel
theorem checkRow1205:slicePass sieveCap 1205=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h38:j<38
  · exact section_at cert1205_0 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert1205_38 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert1205_42 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert1205_46 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1205_50 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1205_54 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1205_58 (by omega) (by omega)
  by_cases h66:j<66
  · exact section_at cert1205_62 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1205_66 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1205_70 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1205_74 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1205_78 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1205_82 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1205_86 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1205_90 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1205_94 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert1205_98 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1205_102 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1205_106 (by omega) (by omega)
  by_cases h114:j<114
  · exact section_at cert1205_110 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1205_114 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1205_118 (by omega) (by omega)
  by_cases h126:j<126
  · exact section_at cert1205_122 (by omega) (by omega)
  exact section_at cert1205_126 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
