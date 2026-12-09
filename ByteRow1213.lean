import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_0:sectionPass 1213 0 8=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_8:sectionPass 1213 8 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_11:sectionPass 1213 11 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_14:sectionPass 1213 14 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_17:sectionPass 1213 17 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_20:sectionPass 1213 20 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_23:sectionPass 1213 23 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_26:sectionPass 1213 26 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_29:sectionPass 1213 29 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_32:sectionPass 1213 32 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_35:sectionPass 1213 35 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_38:sectionPass 1213 38 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_41:sectionPass 1213 41 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_44:sectionPass 1213 44 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_47:sectionPass 1213 47 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_50:sectionPass 1213 50 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_53:sectionPass 1213 53 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_56:sectionPass 1213 56 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_59:sectionPass 1213 59 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_62:sectionPass 1213 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_65:sectionPass 1213 65 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1213_129:sectionPass 1213 129 45=true := by decide +kernel
theorem checkRow1213:slicePass sieveCap 1213=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h8:j<8
  · exact section_at cert1213_0 (by omega) (by omega)
  by_cases h11:j<11
  · exact section_at cert1213_8 (by omega) (by omega)
  by_cases h14:j<14
  · exact section_at cert1213_11 (by omega) (by omega)
  by_cases h17:j<17
  · exact section_at cert1213_14 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1213_17 (by omega) (by omega)
  by_cases h23:j<23
  · exact section_at cert1213_20 (by omega) (by omega)
  by_cases h26:j<26
  · exact section_at cert1213_23 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert1213_26 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1213_29 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert1213_32 (by omega) (by omega)
  by_cases h38:j<38
  · exact section_at cert1213_35 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert1213_38 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1213_41 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert1213_44 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert1213_47 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert1213_50 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert1213_53 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert1213_56 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert1213_59 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1213_62 (by omega) (by omega)
  by_cases h129:j<129
  · exact section_at cert1213_65 (by omega) (by omega)
  exact section_at cert1213_129 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
