import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_0:sectionPass 1201 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_64:sectionPass 1201 64 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_67:sectionPass 1201 67 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_70:sectionPass 1201 70 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_73:sectionPass 1201 73 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_76:sectionPass 1201 76 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_79:sectionPass 1201 79 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_82:sectionPass 1201 82 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_85:sectionPass 1201 85 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_88:sectionPass 1201 88 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_91:sectionPass 1201 91 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_94:sectionPass 1201 94 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_97:sectionPass 1201 97 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_100:sectionPass 1201 100 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_103:sectionPass 1201 103 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_106:sectionPass 1201 106 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_109:sectionPass 1201 109 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_112:sectionPass 1201 112 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_115:sectionPass 1201 115 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_118:sectionPass 1201 118 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_121:sectionPass 1201 121 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_124:sectionPass 1201 124 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_127:sectionPass 1201 127 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_130:sectionPass 1201 130 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_133:sectionPass 1201 133 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_136:sectionPass 1201 136 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_139:sectionPass 1201 139 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1201_142:sectionPass 1201 142 30=true := by decide +kernel
theorem checkRow1201:slicePass sieveCap 1201=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h64:j<64
  · exact section_at cert1201_0 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert1201_64 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1201_67 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1201_70 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1201_73 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1201_76 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1201_79 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1201_82 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert1201_85 (by omega) (by omega)
  by_cases h91:j<91
  · exact section_at cert1201_88 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1201_91 (by omega) (by omega)
  by_cases h97:j<97
  · exact section_at cert1201_94 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1201_97 (by omega) (by omega)
  by_cases h103:j<103
  · exact section_at cert1201_100 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert1201_103 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1201_106 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert1201_109 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1201_112 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1201_115 (by omega) (by omega)
  by_cases h121:j<121
  · exact section_at cert1201_118 (by omega) (by omega)
  by_cases h124:j<124
  · exact section_at cert1201_121 (by omega) (by omega)
  by_cases h127:j<127
  · exact section_at cert1201_124 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1201_127 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1201_130 (by omega) (by omega)
  by_cases h136:j<136
  · exact section_at cert1201_133 (by omega) (by omega)
  by_cases h139:j<139
  · exact section_at cert1201_136 (by omega) (by omega)
  by_cases h142:j<142
  · exact section_at cert1201_139 (by omega) (by omega)
  exact section_at cert1201_142 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
