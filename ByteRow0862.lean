import QuickPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow862 : slicePass sieveCap 862=true := quick_slice_sound (by decide +kernel)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
