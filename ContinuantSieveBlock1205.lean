import QuickPhaseSieve
import ByteRow1205
import ByteRow1206
import ByteRow1207
import ByteRow1208
import ByteRow1209
import ByteRow1210
import ByteRow1211
import ByteRow1212
import ByteRow1213
import ByteRow1214
import ByteRow1215
import ByteRow1216
import ByteRow1217
import ByteRow1218
import ByteRow1219
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checkRow1220 : slicePass sieveCap 1220=true := quick_slice_sound (by decide +kernel)
theorem sieveBlock1205 : blockPass 1205 16=true := by
  apply List.all_eq_true.mpr
  intro j H
  have size:j<16:=List.mem_range.mp H
  interval_cases j
  · exact checkRow1205
  · exact checkRow1206
  · exact checkRow1207
  · exact checkRow1208
  · exact checkRow1209
  · exact checkRow1210
  · exact checkRow1211
  · exact checkRow1212
  · exact checkRow1213
  · exact checkRow1214
  · exact checkRow1215
  · exact checkRow1216
  · exact checkRow1217
  · exact checkRow1218
  · exact checkRow1219
  · exact checkRow1220
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
