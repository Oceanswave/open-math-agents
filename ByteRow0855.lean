import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_0:sectionPass 855 0 19=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_19:sectionPass 855 19 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_24:sectionPass 855 24 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_29:sectionPass 855 29 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_34:sectionPass 855 34 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_39:sectionPass 855 39 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_44:sectionPass 855 44 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_49:sectionPass 855 49 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_54:sectionPass 855 54 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_59:sectionPass 855 59 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_64:sectionPass 855 64 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_69:sectionPass 855 69 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert855_74:sectionPass 855 74 49=true := by decide +kernel
theorem checkRow855:slicePass sieveCap 855=true:=by
  apply slice_of_segments
  intro j H
  change j<123 at H
  by_cases h19:j<19
  · exact section_at cert855_0 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert855_19 (by omega) (by omega)
  by_cases h29:j<29
  · exact section_at cert855_24 (by omega) (by omega)
  by_cases h34:j<34
  · exact section_at cert855_29 (by omega) (by omega)
  by_cases h39:j<39
  · exact section_at cert855_34 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert855_39 (by omega) (by omega)
  by_cases h49:j<49
  · exact section_at cert855_44 (by omega) (by omega)
  by_cases h54:j<54
  · exact section_at cert855_49 (by omega) (by omega)
  by_cases h59:j<59
  · exact section_at cert855_54 (by omega) (by omega)
  by_cases h64:j<64
  · exact section_at cert855_59 (by omega) (by omega)
  by_cases h69:j<69
  · exact section_at cert855_64 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert855_69 (by omega) (by omega)
  exact section_at cert855_74 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
