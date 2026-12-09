import QuickPhaseSieve
import ByteRow1686
import ByteRow1687
import ByteRow1688
import ByteRow1689
import ByteRow1690
import ByteRow1691
import ByteRow1692
import ByteRow1693
import ByteRow1694
import ByteRow1695
import ByteRow1696
import ByteRow1697
import ByteRow1698
import ByteRow1699
import ByteRow1700
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1685 : slicePass sieveCap 1685=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock1685 : blockPass 1685 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow1685
  · exact checkRow1686
  · exact checkRow1687
  · exact checkRow1688
  · exact checkRow1689
  · exact checkRow1690
  · exact checkRow1691
  · exact checkRow1692
  · exact checkRow1693
  · exact checkRow1694
  · exact checkRow1695
  · exact checkRow1696
  · exact checkRow1697
  · exact checkRow1698
  · exact checkRow1699
  · exact checkRow1700
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
