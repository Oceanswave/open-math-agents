import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_0:sectionPass 845 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_64:sectionPass 845 64 32=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_96:sectionPass 845 96 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_100:sectionPass 845 100 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_104:sectionPass 845 104 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_108:sectionPass 845 108 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_112:sectionPass 845 112 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert845_116:sectionPass 845 116 5=true := by decide +kernel
theorem checkRow845:slicePass sieveCap 845=true:=by
  apply slice_of_segments
  intro j H
  change j<121 at H
  by_cases h64:j<64
  · exact section_at cert845_0 (by omega) (by omega)
  by_cases h96:j<96
  · exact section_at cert845_64 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert845_96 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert845_100 (by omega) (by omega)
  by_cases h108:j<108
  · exact section_at cert845_104 (by omega) (by omega)
  by_cases h112:j<112
  · exact section_at cert845_108 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert845_112 (by omega) (by omega)
  exact section_at cert845_116 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
