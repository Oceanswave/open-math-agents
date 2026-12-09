import RunSlice87x5LeftLow
import RunSlice87x5LeftHigh
import RunSlice87x5RightLow
import RunSlice87x5RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x5
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 6 5 70 6 71 671088640 134217728)=1636041:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice87x5LeftLow.correct, RunSlice87x5LeftHigh.correct, RunSlice87x5RightLow.correct, RunSlice87x5RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 671088640 134217728=1636041:=by
  rw [boundary_slice (K:=6) (j:=5) (k:=70) (J:=6) (H:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice87x5
