import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_0:sectionPass 857 0 9=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_9:sectionPass 857 9 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_12:sectionPass 857 12 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_15:sectionPass 857 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_18:sectionPass 857 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_21:sectionPass 857 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_24:sectionPass 857 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_27:sectionPass 857 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_30:sectionPass 857 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_33:sectionPass 857 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_36:sectionPass 857 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_39:sectionPass 857 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_42:sectionPass 857 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_45:sectionPass 857 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_48:sectionPass 857 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_51:sectionPass 857 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_54:sectionPass 857 54 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert857_118:sectionPass 857 118 5=true := by decide +kernel
theorem checkRow857:slicePass sieveCap 857=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h9:j<9
  · exact section_at cert857_0 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert857_9 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert857_12 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert857_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert857_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert857_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert857_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert857_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert857_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert857_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert857_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert857_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert857_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert857_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert857_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert857_51 (by omega) (by omega)
  by_cases h118:j<118
  · exact section_at cert857_54 (by omega) (by omega)
  exact section_at cert857_118 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
