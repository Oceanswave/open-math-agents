import RunSlice85x8LeftLow
import RunSlice85x8LeftHigh
import RunSlice85x8RightLow
import RunSlice85x8RightHigh
namespace FourthKernel.RunStatistics.RunSlice85x8
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 67108864 (boundaryWindow 4 4 69 3 68 1073741824 67108864)=155188:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice85x8LeftLow.correct, RunSlice85x8LeftHigh.correct, RunSlice85x8RightLow.correct, RunSlice85x8RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 1073741824 67108864=155188:=by
  rw [boundary_slice (K:=4) (j:=4) (k:=69) (J:=3) (H:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice85x8
