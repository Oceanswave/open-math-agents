import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_0:sectionPass 600 0 43=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_43:sectionPass 600 43 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_48:sectionPass 600 48 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_53:sectionPass 600 53 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_58:sectionPass 600 58 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_63:sectionPass 600 63 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_68:sectionPass 600 68 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert600_73:sectionPass 600 73 13=true := by decide +kernel
theorem checkRow600:slicePass sieveCap 600=true:=by
  apply slice_of_segments
  intro j H
  change j<86 at H
  by_cases h43:j<43
  · exact section_at cert600_0 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert600_43 (by omega) (by omega)
  by_cases h53:j<53
  · exact section_at cert600_48 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert600_53 (by omega) (by omega)
  by_cases h63:j<63
  · exact section_at cert600_58 (by omega) (by omega)
  by_cases h68:j<68
  · exact section_at cert600_63 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert600_68 (by omega) (by omega)
  exact section_at cert600_73 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
