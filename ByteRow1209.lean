import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_0:sectionPass 1209 0 24=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_24:sectionPass 1209 24 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_29:sectionPass 1209 29 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_34:sectionPass 1209 34 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_39:sectionPass 1209 39 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_44:sectionPass 1209 44 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_49:sectionPass 1209 49 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_54:sectionPass 1209 54 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_59:sectionPass 1209 59 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_64:sectionPass 1209 64 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_69:sectionPass 1209 69 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_74:sectionPass 1209 74 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_79:sectionPass 1209 79 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_84:sectionPass 1209 84 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_89:sectionPass 1209 89 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_94:sectionPass 1209 94 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_99:sectionPass 1209 99 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_104:sectionPass 1209 104 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1209_109:sectionPass 1209 109 64=true := by decide +kernel
theorem checkRow1209:slicePass sieveCap 1209=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h24:j<24
  · exact section_at cert1209_0 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert1209_24 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert1209_29 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert1209_34 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1209_39 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1209_44 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert1209_49 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1209_54 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert1209_59 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert1209_64 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert1209_69 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1209_74 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1209_79 (by omega) (by omega)
  by_cases h89:j<89
  · exact section_at cert1209_84 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert1209_89 (by omega) (by omega)
  by_cases h99:j<99
  · exact section_at cert1209_94 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1209_99 (by omega) (by omega)
  by_cases h109:j<109
  · exact section_at cert1209_104 (by omega) (by omega)
  exact section_at cert1209_109 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
