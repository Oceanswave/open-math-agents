import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_0:sectionPass 847 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_64:sectionPass 847 64 10=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_74:sectionPass 847 74 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_78:sectionPass 847 78 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_82:sectionPass 847 82 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_86:sectionPass 847 86 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_90:sectionPass 847 90 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_94:sectionPass 847 94 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_98:sectionPass 847 98 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_102:sectionPass 847 102 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert847_106:sectionPass 847 106 16=true := by decide +kernel
theorem checkRow847:slicePass sieveCap 847=true:=by
  apply slice_of_segments
  intro j H
  change j<122 at H
  by_cases h64:j<64
  · exact section_at cert847_0 (by omega) (by omega)
  by_cases h74:j<74
  · exact section_at cert847_64 (by omega) (by omega)
  by_cases h78:j<78
  · exact section_at cert847_74 (by omega) (by omega)
  by_cases h82:j<82
  · exact section_at cert847_78 (by omega) (by omega)
  by_cases h86:j<86
  · exact section_at cert847_82 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert847_86 (by omega) (by omega)
  by_cases h94:j<94
  · exact section_at cert847_90 (by omega) (by omega)
  by_cases h98:j<98
  · exact section_at cert847_94 (by omega) (by omega)
  by_cases h102:j<102
  · exact section_at cert847_98 (by omega) (by omega)
  by_cases h106:j<106
  · exact section_at cert847_102 (by omega) (by omega)
  exact section_at cert847_106 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
