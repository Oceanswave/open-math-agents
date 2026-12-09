import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_0:sectionPass 601 0 29=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_29:sectionPass 601 29 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_32:sectionPass 601 32 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_35:sectionPass 601 35 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_38:sectionPass 601 38 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_41:sectionPass 601 41 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_44:sectionPass 601 44 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_47:sectionPass 601 47 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_50:sectionPass 601 50 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_53:sectionPass 601 53 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_56:sectionPass 601 56 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_59:sectionPass 601 59 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_62:sectionPass 601 62 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_65:sectionPass 601 65 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert601_68:sectionPass 601 68 18=true := by decide +kernel
theorem checkRow601:slicePass sieveCap 601=true:=by
  apply slice_of_segments
  intro j H
  change j<86 at H
  by_cases h29:j<29
  · exact section_at cert601_0 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert601_29 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert601_32 (by omega) (by omega)
  by_cases h38:j<38
  · exact section_at cert601_35 (by omega) (by omega)
  by_cases h41:j<41
  · exact section_at cert601_38 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert601_41 (by omega) (by omega)
  by_cases h47:j<47
  · exact section_at cert601_44 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert601_47 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert601_50 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert601_53 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert601_56 (by omega) (by omega)
  by_cases h62:j<62
  · exact section_at cert601_59 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert601_62 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert601_65 (by omega) (by omega)
  exact section_at cert601_68 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
