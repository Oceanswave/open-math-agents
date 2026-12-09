import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_0:sectionPass 1211 0 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_16:sectionPass 1211 16 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_19:sectionPass 1211 19 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_22:sectionPass 1211 22 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_25:sectionPass 1211 25 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_28:sectionPass 1211 28 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_31:sectionPass 1211 31 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_34:sectionPass 1211 34 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_37:sectionPass 1211 37 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_40:sectionPass 1211 40 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_43:sectionPass 1211 43 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_46:sectionPass 1211 46 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_49:sectionPass 1211 49 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_52:sectionPass 1211 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_55:sectionPass 1211 55 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_58:sectionPass 1211 58 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_61:sectionPass 1211 61 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_64:sectionPass 1211 64 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_67:sectionPass 1211 67 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_70:sectionPass 1211 70 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_73:sectionPass 1211 73 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_76:sectionPass 1211 76 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_79:sectionPass 1211 79 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_82:sectionPass 1211 82 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_85:sectionPass 1211 85 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_88:sectionPass 1211 88 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1211_152:sectionPass 1211 152 22=true := by decide +kernel
theorem checkRow1211:slicePass sieveCap 1211=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h16:j<16
  · exact section_at cert1211_0 (by omega) (by omega)
  by_cases h19:j<19
  · exact section_at cert1211_16 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert1211_19 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1211_22 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1211_25 (by omega) (by omega)
  by_cases h31:j<31
  · exact section_at cert1211_28 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert1211_31 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1211_34 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1211_37 (by omega) (by omega)
  by_cases h43:j<43
  · exact section_at cert1211_40 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert1211_43 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1211_46 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1211_49 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1211_52 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1211_55 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert1211_58 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert1211_61 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert1211_64 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1211_67 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1211_70 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1211_73 (by omega) (by omega)
  by_cases h79:j<79
  · exact section_at cert1211_76 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert1211_79 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1211_82 (by omega) (by omega)
  by_cases h88:j<88
  · exact section_at cert1211_85 (by omega) (by omega)
  by_cases h152:j<152
  · exact section_at cert1211_88 (by omega) (by omega)
  exact section_at cert1211_152 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
