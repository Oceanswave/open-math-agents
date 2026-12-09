import BoundaryWindowSharing
import RunSlice86x9RightLow
namespace FourthKernel.RunStatistics.RunSlice87x9LeftLow
noncomputable def numeral:ℕ:=RunSlice86x9RightLow.numeral
theorem correct:lowWindow 6 5 1207959552 134217728=numeral:=by
  rw [shared_low 6 5 5 1207959552 134217728 (by decide) (by decide)];exact RunSlice86x9RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x9LeftLow
