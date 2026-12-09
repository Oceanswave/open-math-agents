import RunSlice87x7LeftLow
import RunSlice87x7LeftHigh
import RunSlice87x7RightLow
import RunSlice87x7RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x7
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 6 5 70 6 71 939524096 134217728)=1330954:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice87x7LeftLow.correct, RunSlice87x7LeftHigh.correct, RunSlice87x7RightLow.correct, RunSlice87x7RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 939524096 134217728=1330954:=by
  rw [boundary_slice (K:=6) (j:=5) (k:=70) (J:=6) (H:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice87x7
