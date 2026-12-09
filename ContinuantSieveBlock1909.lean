import PrunedPhaseBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem sieveBlock1909 : blockPass 1909 16=true := fastBlock_sound (by decide +kernel)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
