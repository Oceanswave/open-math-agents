import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_0:sectionPass 603 0 20=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_20:sectionPass 603 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_24:sectionPass 603 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_28:sectionPass 603 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_32:sectionPass 603 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_36:sectionPass 603 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_40:sectionPass 603 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_44:sectionPass 603 44 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_48:sectionPass 603 48 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_52:sectionPass 603 52 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_56:sectionPass 603 56 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert603_60:sectionPass 603 60 27=true := by decide +kernel
theorem checkRow603:slicePass sieveCap 603=true:=by
  apply slice_of_segments
  intro j H
  change j<87 at H
  by_cases h20:j<20
  · exact section_at cert603_0 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert603_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert603_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert603_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert603_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert603_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert603_40 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert603_44 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert603_48 (by omega) (by omega)
  by_cases h56:j<56
  · exact section_at cert603_52 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert603_56 (by omega) (by omega)
  exact section_at cert603_60 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
