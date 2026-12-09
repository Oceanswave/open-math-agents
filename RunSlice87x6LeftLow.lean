import BoundaryWindowSharing
import RunSlice86x6RightLow
namespace FourthKernel.RunStatistics.RunSlice87x6LeftLow
noncomputable def numeral:ℕ:=RunSlice86x6RightLow.numeral
theorem correct:lowWindow 6 5 805306368 134217728=numeral:=by
  rw [shared_low 6 5 5 805306368 134217728 (by decide) (by decide)];exact RunSlice86x6RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x6LeftLow
