import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_0:sectionPass 1215 0 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_5:sectionPass 1215 5 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_10:sectionPass 1215 10 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_15:sectionPass 1215 15 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_20:sectionPass 1215 20 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_25:sectionPass 1215 25 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_30:sectionPass 1215 30 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_35:sectionPass 1215 35 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_40:sectionPass 1215 40 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_104:sectionPass 1215 104 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1215_168:sectionPass 1215 168 6=true := by decide +kernel
theorem checkRow1215:slicePass sieveCap 1215=true:=by
  apply slice_of_segments
  intro j H
  change j<174 at H
  by_cases h5:j<5
  · exact section_at cert1215_0 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert1215_5 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1215_10 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1215_15 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1215_20 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1215_25 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert1215_30 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1215_35 (by omega) (by omega)
  by_cases h104:j<104
  · exact section_at cert1215_40 (by omega) (by omega)
  by_cases h168:j<168
  · exact section_at cert1215_104 (by omega) (by omega)
  exact section_at cert1215_168 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
