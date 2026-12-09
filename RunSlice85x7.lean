import RunSlice85x7LeftLow
import RunSlice85x7LeftHigh
import RunSlice85x7RightLow
import RunSlice85x7RightHigh
namespace FourthKernel.RunStatistics.RunSlice85x7
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 4 4 69 3 68 939524096 134217728)=1082877:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice85x7LeftLow.correct, RunSlice85x7LeftHigh.correct, RunSlice85x7RightLow.correct, RunSlice85x7RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 939524096 134217728=1082877:=by
  rw [boundary_slice (K:=4) (j:=4) (k:=69) (J:=3) (H:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice85x7
