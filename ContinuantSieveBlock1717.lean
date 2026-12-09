import QuickPhaseSieve
import ByteRow1717
import ByteRow1718
import ByteRow1719
import ByteRow1720
import ByteRow1721
import ByteRow1722
import ByteRow1723
import ByteRow1724
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1725 : slicePass sieveCap 1725=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1726 : slicePass sieveCap 1726=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1727 : slicePass sieveCap 1727=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1728 : slicePass sieveCap 1728=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1729 : slicePass sieveCap 1729=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1730 : slicePass sieveCap 1730=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1731 : slicePass sieveCap 1731=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1732 : slicePass sieveCap 1732=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock1717 : blockPass 1717 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow1717
  · exact checkRow1718
  · exact checkRow1719
  · exact checkRow1720
  · exact checkRow1721
  · exact checkRow1722
  · exact checkRow1723
  · exact checkRow1724
  · exact checkRow1725
  · exact checkRow1726
  · exact checkRow1727
  · exact checkRow1728
  · exact checkRow1729
  · exact checkRow1730
  · exact checkRow1731
  · exact checkRow1732
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
