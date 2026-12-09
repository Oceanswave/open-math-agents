import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_0:sectionPass 1200 0 64=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_64:sectionPass 1200 64 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_80:sectionPass 1200 80 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_85:sectionPass 1200 85 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_90:sectionPass 1200 90 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_95:sectionPass 1200 95 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_100:sectionPass 1200 100 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_105:sectionPass 1200 105 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_110:sectionPass 1200 110 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_115:sectionPass 1200 115 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_120:sectionPass 1200 120 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_125:sectionPass 1200 125 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_130:sectionPass 1200 130 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_135:sectionPass 1200 135 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_140:sectionPass 1200 140 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cert1200_145:sectionPass 1200 145 27=true := by decide +kernel
theorem checkRow1200:slicePass sieveCap 1200=true:=by
  apply slice_of_segments
  intro j H
  change j<172 at H
  by_cases h64:j<64
  · exact section_at cert1200_0 (by omega) (by omega)
  by_cases h80:j<80
  · exact section_at cert1200_64 (by omega) (by omega)
  by_cases h85:j<85
  · exact section_at cert1200_80 (by omega) (by omega)
  by_cases h90:j<90
  · exact section_at cert1200_85 (by omega) (by omega)
  by_cases h95:j<95
  · exact section_at cert1200_90 (by omega) (by omega)
  by_cases h100:j<100
  · exact section_at cert1200_95 (by omega) (by omega)
  by_cases h105:j<105
  · exact section_at cert1200_100 (by omega) (by omega)
  by_cases h110:j<110
  · exact section_at cert1200_105 (by omega) (by omega)
  by_cases h115:j<115
  · exact section_at cert1200_110 (by omega) (by omega)
  by_cases h120:j<120
  · exact section_at cert1200_115 (by omega) (by omega)
  by_cases h125:j<125
  · exact section_at cert1200_120 (by omega) (by omega)
  by_cases h130:j<130
  · exact section_at cert1200_125 (by omega) (by omega)
  by_cases h135:j<135
  · exact section_at cert1200_130 (by omega) (by omega)
  by_cases h140:j<140
  · exact section_at cert1200_135 (by omega) (by omega)
  by_cases h145:j<145
  · exact section_at cert1200_140 (by omega) (by omega)
  exact section_at cert1200_145 (by omega) (by omega)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
