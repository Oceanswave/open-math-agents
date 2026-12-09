import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_0:sectionPass 604 0 15=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_15:sectionPass 604 15 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_18:sectionPass 604 18 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_21:sectionPass 604 21 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_24:sectionPass 604 24 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_27:sectionPass 604 27 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_30:sectionPass 604 30 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_33:sectionPass 604 33 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_36:sectionPass 604 36 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_39:sectionPass 604 39 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_42:sectionPass 604 42 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_45:sectionPass 604 45 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_48:sectionPass 604 48 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_51:sectionPass 604 51 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_54:sectionPass 604 54 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert604_57:sectionPass 604 57 30=true := by decide +kernel
theorem checkRow604:slicePass sieveCap 604=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h15:j<15
  · exact section_at cert604_0 (by omega) (by omega)
  by_cases h18:j<18
  · exact section_at cert604_15 (by omega) (by omega)
  by_cases h21:j<21
  · exact section_at cert604_18 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert604_21 (by omega) (by omega)
  by_cases h27:j<27
  · exact section_at cert604_24 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert604_27 (by omega) (by omega)
  by_cases h33:j<33
  · exact section_at cert604_30 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert604_33 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert604_36 (by omega) (by omega)
  by_cases h42:j<42
  · exact section_at cert604_39 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert604_42 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert604_45 (by omega) (by omega)
  by_cases h51:j<51
  · exact section_at cert604_48 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert604_51 (by omega) (by omega)
  by_cases h57:j<57
  · exact section_at cert604_54 (by omega) (by omega)
  exact section_at cert604_57 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
