import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_0:sectionPass 605 0 12=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_12:sectionPass 605 12 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_16:sectionPass 605 16 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_20:sectionPass 605 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_24:sectionPass 605 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_28:sectionPass 605 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_32:sectionPass 605 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_36:sectionPass 605 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_40:sectionPass 605 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_44:sectionPass 605 44 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert605_48:sectionPass 605 48 39=true := by decide +kernel
theorem checkRow605:slicePass sieveCap 605=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h12:j<12
  · exact section_at cert605_0 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert605_12 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert605_16 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert605_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert605_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert605_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert605_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert605_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert605_40 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert605_44 (by omega) (by omega)
  exact section_at cert605_48 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
