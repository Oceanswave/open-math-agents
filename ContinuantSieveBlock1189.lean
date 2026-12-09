import QuickPhaseSieve
import ByteRow1192
import ByteRow1193
import ByteRow1194
import ByteRow1195
import ByteRow1196
import ByteRow1197
import ByteRow1198
import ByteRow1199
import ByteRow1200
import ByteRow1201
import ByteRow1202
import ByteRow1203
import ByteRow1204
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1189 : slicePass sieveCap 1189=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1190 : slicePass sieveCap 1190=true := quick_slice_sound (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1191 : slicePass sieveCap 1191=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock1189 : blockPass 1189 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow1189
  · exact checkRow1190
  · exact checkRow1191
  · exact checkRow1192
  · exact checkRow1193
  · exact checkRow1194
  · exact checkRow1195
  · exact checkRow1196
  · exact checkRow1197
  · exact checkRow1198
  · exact checkRow1199
  · exact checkRow1200
  · exact checkRow1201
  · exact checkRow1202
  · exact checkRow1203
  · exact checkRow1204
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
