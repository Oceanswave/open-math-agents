import PrunedPhaseBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem sieveBlock1221 : blockPass 1221 16=true := fastBlock_sound (by decide +kernel)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
