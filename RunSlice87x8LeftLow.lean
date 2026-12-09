import BoundaryWindowSharing
import RunSlice86x8RightLow
namespace FourthKernel.RunStatistics.RunSlice87x8LeftLow
noncomputable def numeral:ℕ:=RunSlice86x8RightLow.numeral
theorem correct:lowWindow 6 5 1073741824 134217728=numeral:=by
  rw [shared_low 6 5 5 1073741824 134217728 (by decide) (by decide)];exact RunSlice86x8RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x8LeftLow
