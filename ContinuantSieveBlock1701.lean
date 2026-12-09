import QuickPhaseSieve
import ByteRow1701
import ByteRow1702
import ByteRow1703
import ByteRow1704
import ByteRow1705
import ByteRow1706
import ByteRow1707
import ByteRow1708
import ByteRow1709
import ByteRow1710
import ByteRow1711
import ByteRow1712
import ByteRow1713
import ByteRow1714
import ByteRow1715
import ByteRow1716
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
theorem sieveBlock1701 : blockPass 1701 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow1701
  · exact checkRow1702
  · exact checkRow1703
  · exact checkRow1704
  · exact checkRow1705
  · exact checkRow1706
  · exact checkRow1707
  · exact checkRow1708
  · exact checkRow1709
  · exact checkRow1710
  · exact checkRow1711
  · exact checkRow1712
  · exact checkRow1713
  · exact checkRow1714
  · exact checkRow1715
  · exact checkRow1716
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
