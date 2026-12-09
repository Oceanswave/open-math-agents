import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_0:sectionPass 1206 0 35=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_35:sectionPass 1206 35 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_39:sectionPass 1206 39 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_43:sectionPass 1206 43 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_47:sectionPass 1206 47 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_51:sectionPass 1206 51 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_55:sectionPass 1206 55 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_59:sectionPass 1206 59 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_63:sectionPass 1206 63 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_67:sectionPass 1206 67 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_71:sectionPass 1206 71 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_75:sectionPass 1206 75 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_79:sectionPass 1206 79 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_83:sectionPass 1206 83 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_87:sectionPass 1206 87 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_91:sectionPass 1206 91 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_95:sectionPass 1206 95 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_99:sectionPass 1206 99 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_103:sectionPass 1206 103 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_107:sectionPass 1206 107 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_111:sectionPass 1206 111 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_115:sectionPass 1206 115 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_119:sectionPass 1206 119 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1206_123:sectionPass 1206 123 50=true := by decide +kernel
theorem checkRow1206:slicePass sieveCap 1206=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h35:j<35
  · exact section_at cert1206_0 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert1206_35 (by omega) (by omega)
  by_cases h43:j<43
  · exact section_at cert1206_39 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert1206_43 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert1206_47 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1206_51 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1206_55 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert1206_59 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert1206_63 (by omega) (by omega)
  by_cases h71:j<71
  · exact section_at cert1206_67 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1206_71 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1206_75 (by omega) (by omega)
  by_cases h83:j<83
  · exact section_at cert1206_79 (by omega) (by omega)
  by_cases h87:j<87
  · exact section_at cert1206_83 (by omega) (by omega)
  by_cases h91:j<91
  · exact section_at cert1206_87 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1206_91 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1206_95 (by omega) (by omega)
  by_cases h103:j<103
  · exact section_at cert1206_99 (by omega) (by omega)
  by_cases h107:j<107
  · exact section_at cert1206_103 (by omega) (by omega)
  by_cases h111:j<111
  · exact section_at cert1206_107 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1206_111 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1206_115 (by omega) (by omega)
  by_cases h123:j<123
  · exact section_at cert1206_119 (by omega) (by omega)
  exact section_at cert1206_123 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
