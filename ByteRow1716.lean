import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_0:sectionPass 1716 0 10=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_10:sectionPass 1716 10 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_15:sectionPass 1716 15 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_20:sectionPass 1716 20 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_25:sectionPass 1716 25 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_30:sectionPass 1716 30 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_35:sectionPass 1716 35 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_40:sectionPass 1716 40 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_45:sectionPass 1716 45 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_50:sectionPass 1716 50 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_55:sectionPass 1716 55 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_60:sectionPass 1716 60 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_65:sectionPass 1716 65 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_70:sectionPass 1716 70 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_75:sectionPass 1716 75 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_80:sectionPass 1716 80 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_85:sectionPass 1716 85 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_149:sectionPass 1716 149 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1716_213:sectionPass 1716 213 33=true := by decide +kernel
theorem checkRow1716:slicePass sieveCap 1716=true:=by
  apply slice_of_segments
  intro j H
  change j<246 at H
  by_cases h10:j<10
  · exact section_at cert1716_0 (by omega) (by omega)
  by_cases h15:j<15
  · exact section_at cert1716_10 (by omega) (by omega)
  by_cases h20:j<20
  · exact section_at cert1716_15 (by omega) (by omega)
  by_cases h25:j<25
  · exact section_at cert1716_20 (by omega) (by omega)
  by_cases h30:j<30
  · exact section_at cert1716_25 (by omega) (by omega)
  by_cases h35:j<35
  · exact section_at cert1716_30 (by omega) (by omega)
  by_cases h40:j<40
  · exact section_at cert1716_35 (by omega) (by omega)
  by_cases h45:j<45
  · exact section_at cert1716_40 (by omega) (by omega)
  by_cases h50:j<50
  · exact section_at cert1716_45 (by omega) (by omega)
  by_cases h55:j<55
  · exact section_at cert1716_50 (by omega) (by omega)
  by_cases h60:j<60
  · exact section_at cert1716_55 (by omega) (by omega)
  by_cases h65:j<65
  · exact section_at cert1716_60 (by omega) (by omega)
  by_cases h70:j<70
  · exact section_at cert1716_65 (by omega) (by omega)
  by_cases h75:j<75
  · exact section_at cert1716_70 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1716_75 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1716_80 (by omega) (by omega)
  by_cases h149:j<149
  · exact section_at cert1716_85 (by omega) (by omega)
  by_cases h213:j<213
  · exact section_at cert1716_149 (by omega) (by omega)
  exact section_at cert1716_213 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
