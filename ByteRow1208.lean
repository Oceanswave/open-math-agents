import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_0:sectionPass 1208 0 26=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_26:sectionPass 1208 26 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_29:sectionPass 1208 29 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_32:sectionPass 1208 32 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_35:sectionPass 1208 35 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_38:sectionPass 1208 38 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_41:sectionPass 1208 41 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_44:sectionPass 1208 44 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_47:sectionPass 1208 47 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_50:sectionPass 1208 50 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_53:sectionPass 1208 53 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_56:sectionPass 1208 56 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_59:sectionPass 1208 59 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_62:sectionPass 1208 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_65:sectionPass 1208 65 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_68:sectionPass 1208 68 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_71:sectionPass 1208 71 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_74:sectionPass 1208 74 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_77:sectionPass 1208 77 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_80:sectionPass 1208 80 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_83:sectionPass 1208 83 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_86:sectionPass 1208 86 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_89:sectionPass 1208 89 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_92:sectionPass 1208 92 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_95:sectionPass 1208 95 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_98:sectionPass 1208 98 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_101:sectionPass 1208 101 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_104:sectionPass 1208 104 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_107:sectionPass 1208 107 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_110:sectionPass 1208 110 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_113:sectionPass 1208 113 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1208_116:sectionPass 1208 116 57=true := by decide +kernel
theorem checkRow1208:slicePass sieveCap 1208=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h26:j<26
  · exact section_at cert1208_0 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert1208_26 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1208_29 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert1208_32 (by omega) (by omega)
  by_cases h38:j<38
  · exact section_at cert1208_35 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert1208_38 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1208_41 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert1208_44 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert1208_47 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert1208_50 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert1208_53 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1208_56 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1208_59 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1208_62 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert1208_65 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert1208_68 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1208_71 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert1208_74 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1208_77 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert1208_80 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert1208_83 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1208_86 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert1208_89 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1208_92 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert1208_95 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert1208_98 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1208_101 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert1208_104 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1208_107 (by omega) (by omega)
  by_cases h113:j<113
  · exact section_at cert1208_110 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1208_113 (by omega) (by omega)
  exact section_at cert1208_116 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
