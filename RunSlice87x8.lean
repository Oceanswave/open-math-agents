import RunSlice87x8LeftLow
import RunSlice87x8LeftHigh
import RunSlice87x8RightLow
import RunSlice87x8RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x8
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 6 5 70 6 71 1073741824 134217728)=2069659:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice87x8LeftLow.correct, RunSlice87x8LeftHigh.correct, RunSlice87x8RightLow.correct, RunSlice87x8RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 1073741824 134217728=2069659:=by
  rw [boundary_slice (K:=6) (j:=5) (k:=70) (J:=6) (H:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice87x8
