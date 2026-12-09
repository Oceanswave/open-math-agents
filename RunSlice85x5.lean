import RunSlice85x5LeftLow
import RunSlice85x5LeftHigh
import RunSlice85x5RightLow
import RunSlice85x5RightHigh
namespace FourthKernel.RunStatistics.RunSlice85x5
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 4 4 69 3 68 671088640 134217728)=837140:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice85x5LeftLow.correct, RunSlice85x5LeftHigh.correct, RunSlice85x5RightLow.correct, RunSlice85x5RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 671088640 134217728=837140:=by
  rw [boundary_slice (K:=4) (j:=4) (k:=69) (J:=3) (H:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice85x5
