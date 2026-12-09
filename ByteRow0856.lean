import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_0:sectionPass 856 0 13=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_13:sectionPass 856 13 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_16:sectionPass 856 16 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_19:sectionPass 856 19 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_22:sectionPass 856 22 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_25:sectionPass 856 25 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_28:sectionPass 856 28 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_31:sectionPass 856 31 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_34:sectionPass 856 34 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_37:sectionPass 856 37 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_40:sectionPass 856 40 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_43:sectionPass 856 43 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_46:sectionPass 856 46 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_49:sectionPass 856 49 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_52:sectionPass 856 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_55:sectionPass 856 55 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_58:sectionPass 856 58 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_61:sectionPass 856 61 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert856_64:sectionPass 856 64 59=true := by decide +kernel
theorem checkRow856:slicePass sieveCap 856=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h13:j<13
  · exact section_at cert856_0 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert856_13 (by omega) (by omega)
  by_cases h19:j<19
  · exact section_at cert856_16 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert856_19 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert856_22 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert856_25 (by omega) (by omega)
  by_cases h31:j<31
  · exact section_at cert856_28 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert856_31 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert856_34 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert856_37 (by omega) (by omega)
  by_cases h43:j<43
  · exact section_at cert856_40 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert856_43 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert856_46 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert856_49 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert856_52 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert856_55 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert856_58 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert856_61 (by omega) (by omega)
  exact section_at cert856_64 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
