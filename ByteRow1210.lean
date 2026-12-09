import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_0:sectionPass 1210 0 20=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_20:sectionPass 1210 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_24:sectionPass 1210 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_28:sectionPass 1210 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_32:sectionPass 1210 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_36:sectionPass 1210 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_40:sectionPass 1210 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_44:sectionPass 1210 44 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_48:sectionPass 1210 48 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_52:sectionPass 1210 52 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_56:sectionPass 1210 56 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_60:sectionPass 1210 60 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_64:sectionPass 1210 64 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_68:sectionPass 1210 68 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_72:sectionPass 1210 72 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_76:sectionPass 1210 76 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_80:sectionPass 1210 80 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_84:sectionPass 1210 84 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_88:sectionPass 1210 88 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_92:sectionPass 1210 92 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_96:sectionPass 1210 96 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_100:sectionPass 1210 100 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1210_164:sectionPass 1210 164 9=true := by decide +kernel
theorem checkRow1210:slicePass sieveCap 1210=true:=by
  apply slice_of_segments
  intro j H
  change j<173 at H
  by_cases h20:j<20
  · exact section_at cert1210_0 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1210_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1210_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1210_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1210_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1210_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1210_40 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1210_44 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1210_48 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert1210_52 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1210_56 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert1210_60 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert1210_64 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert1210_68 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1210_72 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1210_76 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1210_80 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert1210_84 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert1210_88 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert1210_92 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1210_96 (by omega) (by omega)
  by_cases h164:j<164
  · exact section_at cert1210_100 (by omega) (by omega)
  exact section_at cert1210_164 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
