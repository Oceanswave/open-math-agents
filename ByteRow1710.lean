import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_0:sectionPass 1710 0 32=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_32:sectionPass 1710 32 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_37:sectionPass 1710 37 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_42:sectionPass 1710 42 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_47:sectionPass 1710 47 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_52:sectionPass 1710 52 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_57:sectionPass 1710 57 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_62:sectionPass 1710 62 6=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_68:sectionPass 1710 68 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_73:sectionPass 1710 73 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_78:sectionPass 1710 78 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_83:sectionPass 1710 83 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_88:sectionPass 1710 88 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_93:sectionPass 1710 93 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_98:sectionPass 1710 98 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_103:sectionPass 1710 103 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_108:sectionPass 1710 108 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_113:sectionPass 1710 113 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_118:sectionPass 1710 118 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_123:sectionPass 1710 123 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_128:sectionPass 1710 128 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_133:sectionPass 1710 133 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_138:sectionPass 1710 138 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_143:sectionPass 1710 143 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_148:sectionPass 1710 148 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_153:sectionPass 1710 153 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1710_217:sectionPass 1710 217 28=true := by decide +kernel
theorem checkRow1710:slicePass sieveCap 1710=true:=by
  apply slice_of_segments
  intro j H
  change j<245 at H
  by_cases h32:j<32
  · exact section_at cert1710_0 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1710_32 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert1710_37 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert1710_42 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1710_47 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert1710_52 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1710_57 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert1710_62 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1710_68 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert1710_73 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert1710_78 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert1710_83 (by omega) (by omega)
  by_cases h93:j<93
  · exact section_at cert1710_88 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1710_93 (by omega) (by omega)
  by_cases h103:j<103
  · exact section_at cert1710_98 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1710_103 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1710_108 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert1710_113 (by omega) (by omega)
  by_cases h123:j<123
  · exact section_at cert1710_118 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1710_123 (by omega) (by omega)
  by_cases h133:j<133
  · exact section_at cert1710_128 (by omega) (by omega)
  by_cases h138:j<138
  · exact section_at cert1710_133 (by omega) (by omega)
  by_cases h143:j<143
  · exact section_at cert1710_138 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1710_143 (by omega) (by omega)
  by_cases h153:j<153
  · exact section_at cert1710_148 (by omega) (by omega)
  by_cases h217:j<217
  · exact section_at cert1710_153 (by omega) (by omega)
  exact section_at cert1710_217 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
