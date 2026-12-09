import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_0:sectionPass 1722 0 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_5:sectionPass 1722 5 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_10:sectionPass 1722 10 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_15:sectionPass 1722 15 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_20:sectionPass 1722 20 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_84:sectionPass 1722 84 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_148:sectionPass 1722 148 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1722_212:sectionPass 1722 212 35=true := by decide +kernel
theorem checkRow1722:slicePass sieveCap 1722=true:=by
  apply slice_of_segments
  intro j H
  change j<247 at H
  by_cases h5:j<5
  · exact section_at cert1722_0 (by omega) (by omega)
  by_cases h10:j<10
  · exact section_at cert1722_5 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1722_10 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1722_15 (by omega) (by omega)
  by_cases h84:j<84
  · exact section_at cert1722_20 (by omega) (by omega)
  by_cases h148:j<148
  · exact section_at cert1722_84 (by omega) (by omega)
  by_cases h212:j<212
  · exact section_at cert1722_148 (by omega) (by omega)
  exact section_at cert1722_212 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
