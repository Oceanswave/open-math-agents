import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_0:sectionPass 1214 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_4:sectionPass 1214 4 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_7:sectionPass 1214 7 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_10:sectionPass 1214 10 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_13:sectionPass 1214 13 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_16:sectionPass 1214 16 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_19:sectionPass 1214 19 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_22:sectionPass 1214 22 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_25:sectionPass 1214 25 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_28:sectionPass 1214 28 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_31:sectionPass 1214 31 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_34:sectionPass 1214 34 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_37:sectionPass 1214 37 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_40:sectionPass 1214 40 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_43:sectionPass 1214 43 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_46:sectionPass 1214 46 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_49:sectionPass 1214 49 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_52:sectionPass 1214 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_55:sectionPass 1214 55 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1214_119:sectionPass 1214 119 55=true := by decide +kernel
theorem checkRow1214:slicePass sieveCap 1214=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h4:j<4
  · exact section_at cert1214_0 (by omega) (by omega)
  by_cases h7:j<7
  · exact section_at cert1214_4 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert1214_7 (by omega) (by omega)
  by_cases h13:j<13
  · exact section_at cert1214_10 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert1214_13 (by omega) (by omega)
  by_cases h19:j<19
  · exact section_at cert1214_16 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert1214_19 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1214_22 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1214_25 (by omega) (by omega)
  by_cases h31:j<31
  · exact section_at cert1214_28 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert1214_31 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1214_34 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1214_37 (by omega) (by omega)
  by_cases h43:j<43
  · exact section_at cert1214_40 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert1214_43 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1214_46 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1214_49 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1214_52 (by omega) (by omega)
  by_cases h119:j<119
  · exact section_at cert1214_55 (by omega) (by omega)
  exact section_at cert1214_119 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
