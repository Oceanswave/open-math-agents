import RunSlice85x6LeftLow
import RunSlice85x6LeftHigh
import RunSlice85x6RightLow
import RunSlice85x6RightHigh
namespace FourthKernel.RunStatistics.RunSlice85x6
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 4 4 69 3 68 805306368 134217728)=805697:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice85x6LeftLow.correct, RunSlice85x6LeftHigh.correct, RunSlice85x6RightLow.correct, RunSlice85x6RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 805306368 134217728=805697:=by
  rw [boundary_slice (K:=4) (j:=4) (k:=69) (J:=3) (H:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice85x6
