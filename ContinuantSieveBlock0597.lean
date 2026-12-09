import QuickPhaseSieve
import ByteRow0597
import ByteRow0598
import ByteRow0599
import ByteRow0600
import ByteRow0601
import ByteRow0602
import ByteRow0603
import ByteRow0604
import ByteRow0605
import ByteRow0606
import ByteRow0607
import ByteRow0608
import ByteRow0609
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow610 : slicePass sieveCap 610=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow611 : slicePass sieveCap 611=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow612 : slicePass sieveCap 612=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock0597 : blockPass 597 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow597
  · exact checkRow598
  · exact checkRow599
  · exact checkRow600
  · exact checkRow601
  · exact checkRow602
  · exact checkRow603
  · exact checkRow604
  · exact checkRow605
  · exact checkRow606
  · exact checkRow607
  · exact checkRow608
  · exact checkRow609
  · exact checkRow610
  · exact checkRow611
  · exact checkRow612
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
