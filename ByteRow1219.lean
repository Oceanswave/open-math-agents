import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1219 : slicePass sieveCap 1219=true := quick_slice_sound (by decide +kernel)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
