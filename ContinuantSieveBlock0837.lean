import QuickPhaseSieve
import ByteRow0843
import ByteRow0844
import ByteRow0845
import ByteRow0846
import ByteRow0847
import ByteRow0848
import ByteRow0849
import ByteRow0850
import ByteRow0851
import ByteRow0852
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow837 : slicePass sieveCap 837=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow838 : slicePass sieveCap 838=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow839 : slicePass sieveCap 839=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow840 : slicePass sieveCap 840=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow841 : slicePass sieveCap 841=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow842 : slicePass sieveCap 842=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock0837 : blockPass 837 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow837
  · exact checkRow838
  · exact checkRow839
  · exact checkRow840
  · exact checkRow841
  · exact checkRow842
  · exact checkRow843
  · exact checkRow844
  · exact checkRow845
  · exact checkRow846
  · exact checkRow847
  · exact checkRow848
  · exact checkRow849
  · exact checkRow850
  · exact checkRow851
  · exact checkRow852
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
