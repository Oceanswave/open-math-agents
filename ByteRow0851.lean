import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_0:sectionPass 851 0 32=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_32:sectionPass 851 32 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_35:sectionPass 851 35 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_38:sectionPass 851 38 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_41:sectionPass 851 41 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_44:sectionPass 851 44 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_47:sectionPass 851 47 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_50:sectionPass 851 50 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_53:sectionPass 851 53 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_56:sectionPass 851 56 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_59:sectionPass 851 59 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_62:sectionPass 851 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_65:sectionPass 851 65 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_68:sectionPass 851 68 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_71:sectionPass 851 71 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_74:sectionPass 851 74 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_77:sectionPass 851 77 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_80:sectionPass 851 80 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_83:sectionPass 851 83 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_86:sectionPass 851 86 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_89:sectionPass 851 89 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert851_92:sectionPass 851 92 30=true := by decide +kernel
theorem checkRow851:slicePass sieveCap 851=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h32:j<32
  · exact section_at cert851_0 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert851_32 (by omega) (by omega)
  by_cases h38:j<38
  · exact section_at cert851_35 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert851_38 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert851_41 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert851_44 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert851_47 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert851_50 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert851_53 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert851_56 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert851_59 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert851_62 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert851_65 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert851_68 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert851_71 (by omega) (by omega)
  by_cases h77:j<77
  · exact section_at cert851_74 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert851_77 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert851_80 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert851_83 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert851_86 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert851_89 (by omega) (by omega)
  exact section_at cert851_92 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
