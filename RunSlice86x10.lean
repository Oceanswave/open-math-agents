import RunSlice86x10LeftLow
import RunSlice86x10LeftHigh
import RunSlice86x10RightLow
import RunSlice86x10RightHigh
namespace FourthKernel.RunStatistics.RunSlice86x10
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 75533244 (boundaryWindow 5 4 69 5 70 1342177280 75533244)=0:=by
  unfold boundaryWindow sideWindow
  rw [RunSlice86x10LeftLow.correct, RunSlice86x10LeftHigh.correct, RunSlice86x10RightLow.correct, RunSlice86x10RightHigh.correct]
  decide +kernel
theorem slice:populationAt (newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) 1342177280 75533244=0:=by
  rw [boundary_slice (K:=5) (j:=4) (k:=69) (J:=5) (H:=70) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice86x10
