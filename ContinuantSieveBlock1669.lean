import PrunedPhaseBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem sieveBlock1669 : blockPass 1669 16=true := fastBlock_sound (by decide +kernel)
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
