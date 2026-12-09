import QuickPhaseSieve
import ByteRow0853
import ByteRow0854
import ByteRow0855
import ByteRow0856
import ByteRow0857
import ByteRow0858
import ByteRow0859
import ByteRow0860
import ByteRow0861
import ByteRow0862
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow863 : slicePass sieveCap 863=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow864 : slicePass sieveCap 864=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow865 : slicePass sieveCap 865=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow866 : slicePass sieveCap 866=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow867 : slicePass sieveCap 867=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow868 : slicePass sieveCap 868=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock0853 : blockPass 853 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow853
  · exact checkRow854
  · exact checkRow855
  · exact checkRow856
  · exact checkRow857
  · exact checkRow858
  · exact checkRow859
  · exact checkRow860
  · exact checkRow861
  · exact checkRow862
  · exact checkRow863
  · exact checkRow864
  · exact checkRow865
  · exact checkRow866
  · exact checkRow867
  · exact checkRow868
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
