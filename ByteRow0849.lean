import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_0:sectionPass 849 0 52=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_52:sectionPass 849 52 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_56:sectionPass 849 56 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_60:sectionPass 849 60 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_64:sectionPass 849 64 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_68:sectionPass 849 68 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_72:sectionPass 849 72 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_76:sectionPass 849 76 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_80:sectionPass 849 80 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_84:sectionPass 849 84 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_88:sectionPass 849 88 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_92:sectionPass 849 92 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_96:sectionPass 849 96 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert849_100:sectionPass 849 100 22=true := by decide +kernel
theorem checkRow849:slicePass sieveCap 849=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h52:j<52
  · exact section_at cert849_0 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert849_52 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert849_56 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert849_60 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert849_64 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert849_68 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert849_72 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert849_76 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert849_80 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert849_84 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert849_88 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert849_92 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert849_96 (by omega) (by omega)
  exact section_at cert849_100 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
