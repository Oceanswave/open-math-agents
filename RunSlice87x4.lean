import RunSlice87x4LeftLow
import RunSlice87x4LeftHigh
import RunSlice87x4RightLow
import RunSlice87x4RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x4
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 6 5 70 6 71 536870912 134217728)=1903846:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice87x4LeftLow.correct, RunSlice87x4LeftHigh.correct, RunSlice87x4RightLow.correct, RunSlice87x4RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 536870912 134217728=1903846:=by
  rw [boundary_slice (K:=6) (j:=5) (k:=70) (J:=6) (H:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice87x4
