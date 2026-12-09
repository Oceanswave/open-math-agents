import BoundaryWindowSharing
import RunSlice86x10RightLow
namespace FourthKernel.RunStatistics.RunSlice87x10LeftLow
noncomputable def numeral:ℕ:=RunSlice86x10RightLow.numeral
theorem correct:lowWindow 6 5 1342177280 75533244=numeral:=by
  rw [shared_low 6 5 5 1342177280 75533244 (by decide) (by decide)];exact RunSlice86x10RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x10LeftLow
