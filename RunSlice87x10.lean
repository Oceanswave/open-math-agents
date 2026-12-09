import RunSlice87x10LeftLow
import RunSlice87x10LeftHigh
import RunSlice87x10RightLow
import RunSlice87x10RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x10
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 75533244 (boundaryWindow 6 5 70 6 71 1342177280 75533244)=347382:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice87x10LeftLow.correct, RunSlice87x10LeftHigh.correct, RunSlice87x10RightLow.correct, RunSlice87x10RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 1342177280 75533244=347382:=by
  rw [boundary_slice (K:=6) (j:=5) (k:=70) (J:=6) (H:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice87x10
