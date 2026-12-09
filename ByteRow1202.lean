import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_0:sectionPass 1202 0 56=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_56:sectionPass 1202 56 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_59:sectionPass 1202 59 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_62:sectionPass 1202 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_65:sectionPass 1202 65 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_68:sectionPass 1202 68 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_71:sectionPass 1202 71 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_74:sectionPass 1202 74 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_77:sectionPass 1202 77 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_80:sectionPass 1202 80 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_83:sectionPass 1202 83 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_86:sectionPass 1202 86 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_89:sectionPass 1202 89 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_92:sectionPass 1202 92 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_95:sectionPass 1202 95 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_98:sectionPass 1202 98 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_101:sectionPass 1202 101 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_104:sectionPass 1202 104 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_107:sectionPass 1202 107 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_110:sectionPass 1202 110 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_113:sectionPass 1202 113 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_116:sectionPass 1202 116 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_119:sectionPass 1202 119 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_122:sectionPass 1202 122 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_125:sectionPass 1202 125 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_128:sectionPass 1202 128 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_131:sectionPass 1202 131 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_134:sectionPass 1202 134 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1202_137:sectionPass 1202 137 35=true := by decide +kernel
theorem checkRow1202:slicePass sieveCap 1202=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h56:j<56
  · exact section_at cert1202_0 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1202_56 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1202_59 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1202_62 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert1202_65 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert1202_68 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1202_71 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert1202_74 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1202_77 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert1202_80 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1202_83 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1202_86 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert1202_89 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1202_92 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1202_95 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert1202_98 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1202_101 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert1202_104 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1202_107 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1202_110 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1202_113 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1202_116 (by omega) (by omega)
  by_cases h122:j<122
  · exact section_at cert1202_119 (by omega) (by omega)
  by_cases h125:j<125
  · exact section_at cert1202_122 (by omega) (by omega)
  by_cases h128:j<128
  · exact section_at cert1202_125 (by omega) (by omega)
  by_cases h131:j<131
  · exact section_at cert1202_128 (by omega) (by omega)
  by_cases h134:j<134
  · exact section_at cert1202_131 (by omega) (by omega)
  by_cases h137:j<137
  · exact section_at cert1202_134 (by omega) (by omega)
  exact section_at cert1202_137 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
