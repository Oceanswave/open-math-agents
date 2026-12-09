import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_0:sectionPass 858 0 7=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_7:sectionPass 858 7 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_12:sectionPass 858 12 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_17:sectionPass 858 17 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_22:sectionPass 858 22 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_27:sectionPass 858 27 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_32:sectionPass 858 32 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_37:sectionPass 858 37 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_42:sectionPass 858 42 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert858_106:sectionPass 858 106 17=true := by decide +kernel
theorem checkRow858:slicePass sieveCap 858=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h7:j<7
  · exact section_at cert858_0 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert858_7 (by omega) (by omega)
  by_cases h17:j<17
  · exact section_at cert858_12 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert858_17 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert858_22 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert858_27 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert858_32 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert858_37 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert858_42 (by omega) (by omega)
  exact section_at cert858_106 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
