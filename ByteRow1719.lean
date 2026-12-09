import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_0:sectionPass 1719 0 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_4:sectionPass 1719 4 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_8:sectionPass 1719 8 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_12:sectionPass 1719 12 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_16:sectionPass 1719 16 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_20:sectionPass 1719 20 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_24:sectionPass 1719 24 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_28:sectionPass 1719 28 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_32:sectionPass 1719 32 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_36:sectionPass 1719 36 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_40:sectionPass 1719 40 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_44:sectionPass 1719 44 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_48:sectionPass 1719 48 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_52:sectionPass 1719 52 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_116:sectionPass 1719 116 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_180:sectionPass 1719 180 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1719_244:sectionPass 1719 244 2=true := by decide +kernel
theorem checkRow1719:slicePass sieveCap 1719=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h4:j<4
  · exact section_at cert1719_0 (by omega) (by omega)
  by_cases h8:j<8
  · exact section_at cert1719_4 (by omega) (by omega)
  by_cases h12:j<12
  · exact section_at cert1719_8 (by omega) (by omega)
  by_cases h16:j<16
  · exact section_at cert1719_12 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1719_16 (by omega) (by omega)
  by_cases h24:j<24
  · exact section_at cert1719_20 (by omega) (by omega)
  by_cases h28:j<28
  · exact section_at cert1719_24 (by omega) (by omega)
  by_cases h32:j<32
  · exact section_at cert1719_28 (by omega) (by omega)
  by_cases h36:j<36
  · exact section_at cert1719_32 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1719_36 (by omega) (by omega)
  by_cases h44:j<44
  · exact section_at cert1719_40 (by omega) (by omega)
  by_cases h48:j<48
  · exact section_at cert1719_44 (by omega) (by omega)
  by_cases h52:j<52
  · exact section_at cert1719_48 (by omega) (by omega)
  by_cases h116:j<116
  · exact section_at cert1719_52 (by omega) (by omega)
  by_cases h180:j<180
  · exact section_at cert1719_116 (by omega) (by omega)
  by_cases h244:j<244
  · exact section_at cert1719_180 (by omega) (by omega)
  exact section_at cert1719_244 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
