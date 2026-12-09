import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_0:sectionPass 1713 0 20=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_20:sectionPass 1713 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_24:sectionPass 1713 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_28:sectionPass 1713 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_32:sectionPass 1713 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_36:sectionPass 1713 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_40:sectionPass 1713 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_44:sectionPass 1713 44 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_48:sectionPass 1713 48 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_52:sectionPass 1713 52 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_56:sectionPass 1713 56 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_60:sectionPass 1713 60 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_64:sectionPass 1713 64 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_68:sectionPass 1713 68 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_72:sectionPass 1713 72 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_76:sectionPass 1713 76 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_80:sectionPass 1713 80 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_84:sectionPass 1713 84 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_88:sectionPass 1713 88 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_92:sectionPass 1713 92 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_96:sectionPass 1713 96 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_100:sectionPass 1713 100 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_104:sectionPass 1713 104 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_108:sectionPass 1713 108 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_112:sectionPass 1713 112 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_116:sectionPass 1713 116 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_120:sectionPass 1713 120 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1713_184:sectionPass 1713 184 61=true := by decide +kernel
theorem checkRow1713:slicePass sieveCap 1713=true:=by
  apply slice_of_segments
  intro j H
  change j<245 at H
  by_cases h20:j<20
  · exact section_at cert1713_0 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1713_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1713_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1713_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1713_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1713_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1713_40 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1713_44 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1713_48 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert1713_52 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1713_56 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert1713_60 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert1713_64 (by omega) (by omega)
  by_cases h72:j<72
  · exact section_at cert1713_68 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1713_72 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1713_76 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1713_80 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert1713_84 (by omega) (by omega)
  by_cases h92:j<92
  · exact section_at cert1713_88 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert1713_92 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1713_96 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1713_100 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert1713_104 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert1713_108 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1713_112 (by omega) (by omega)
  by_cases h120:j<120
  · exact section_at cert1713_116 (by omega) (by omega)
  by_cases h184:j<184
  · exact section_at cert1713_120 (by omega) (by omega)
  exact section_at cert1713_184 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
