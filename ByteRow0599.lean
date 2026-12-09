import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_0:sectionPass 599 0 52=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_52:sectionPass 599 52 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_55:sectionPass 599 55 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_58:sectionPass 599 58 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_61:sectionPass 599 61 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_64:sectionPass 599 64 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_67:sectionPass 599 67 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_70:sectionPass 599 70 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_73:sectionPass 599 73 3=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert599_76:sectionPass 599 76 10=true := by decide +kernel
theorem checkRow599:slicePass sieveCap 599=true:=by
  apply slice_of_segments
  intro j H
  change j<86 at H
  by_cases h52:j<52
  · exact section_at cert599_0 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert599_52 (by omega) (by omega)
  by_cases h58:j<58
  · exact section_at cert599_55 (by omega) (by omega)
  by_cases h61:j<61
  · exact section_at cert599_58 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert599_61 (by omega) (by omega)
  by_cases h67:j<67
  · exact section_at cert599_64 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert599_67 (by omega) (by omega)
  by_cases h73:j<73
  · exact section_at cert599_70 (by omega) (by omega)
  by_cases h76:j<76
  · exact section_at cert599_73 (by omega) (by omega)
  exact section_at cert599_76 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
