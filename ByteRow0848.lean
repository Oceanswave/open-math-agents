import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_0:sectionPass 848 0 62=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_62:sectionPass 848 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_65:sectionPass 848 65 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_68:sectionPass 848 68 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_71:sectionPass 848 71 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_74:sectionPass 848 74 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_77:sectionPass 848 77 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_80:sectionPass 848 80 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_83:sectionPass 848 83 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_86:sectionPass 848 86 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_89:sectionPass 848 89 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_92:sectionPass 848 92 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_95:sectionPass 848 95 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_98:sectionPass 848 98 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_101:sectionPass 848 101 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert848_104:sectionPass 848 104 18=true := by decide +kernel
theorem checkRow848:slicePass sieveCap 848=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h62:j<62
  · exact section_at cert848_0 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert848_62 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert848_65 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert848_68 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert848_71 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert848_74 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert848_77 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert848_80 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert848_83 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert848_86 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert848_89 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert848_92 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert848_95 (by omega) (by omega)
  by_cases h101:j<101
  · exact section_at cert848_98 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert848_101 (by omega) (by omega)
  exact section_at cert848_104 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
