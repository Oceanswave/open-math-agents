import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_0:sectionPass 1717 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_4:sectionPass 1717 4 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_7:sectionPass 1717 7 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_10:sectionPass 1717 10 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_13:sectionPass 1717 13 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_16:sectionPass 1717 16 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_19:sectionPass 1717 19 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_22:sectionPass 1717 22 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_25:sectionPass 1717 25 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_28:sectionPass 1717 28 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_31:sectionPass 1717 31 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_34:sectionPass 1717 34 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_37:sectionPass 1717 37 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_40:sectionPass 1717 40 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_43:sectionPass 1717 43 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_46:sectionPass 1717 46 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_49:sectionPass 1717 49 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_52:sectionPass 1717 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_55:sectionPass 1717 55 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_58:sectionPass 1717 58 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_61:sectionPass 1717 61 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_64:sectionPass 1717 64 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_67:sectionPass 1717 67 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_70:sectionPass 1717 70 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_73:sectionPass 1717 73 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_76:sectionPass 1717 76 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_140:sectionPass 1717 140 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1717_204:sectionPass 1717 204 42=true := by decide +kernel
theorem checkRow1717:slicePass sieveCap 1717=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h4:j<4
  · exact section_at cert1717_0 (by omega) (by omega)
  by_cases h7:j<7
  · exact section_at cert1717_4 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert1717_7 (by omega) (by omega)
  by_cases h13:j<13
  · exact section_at cert1717_10 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert1717_13 (by omega) (by omega)
  by_cases h19:j<19
  · exact section_at cert1717_16 (by omega) (by omega)
  by_cases h22:j<22
  · exact section_at cert1717_19 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1717_22 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1717_25 (by omega) (by omega)
  by_cases h31:j<31
  · exact section_at cert1717_28 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert1717_31 (by omega) (by omega)
  by_cases h37:j<37
  · exact section_at cert1717_34 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1717_37 (by omega) (by omega)
  by_cases h43:j<43
  · exact section_at cert1717_40 (by omega) (by omega)
  by_cases h46:j<46
  · exact section_at cert1717_43 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert1717_46 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1717_49 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1717_52 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert1717_55 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert1717_58 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert1717_61 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert1717_64 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1717_67 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert1717_70 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert1717_73 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1717_76 (by omega) (by omega)
  by_cases h204:j<204
  · exact section_at cert1717_140 (by omega) (by omega)
  exact section_at cert1717_204 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
