import RunSlice86x5LeftLow
import RunSlice86x5LeftHigh
import RunSlice86x5RightLow
import RunSlice86x5RightHigh
namespace FourthKernel.RunStatistics.RunSlice86x5
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 5 4 69 5 70 671088640 134217728)=695777:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice86x5LeftLow.correct, RunSlice86x5LeftHigh.correct, RunSlice86x5RightLow.correct, RunSlice86x5RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) 671088640 134217728=695777:=by
  rw [boundary_slice (K:=5) (j:=4) (k:=69) (J:=5) (H:=70) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice86x5
