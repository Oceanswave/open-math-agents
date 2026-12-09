import BoundaryWindowSharing
import RunSlice86x7RightLow
namespace FourthKernel.RunStatistics.RunSlice87x7LeftLow
noncomputable def numeral:ℕ:=RunSlice86x7RightLow.numeral
theorem correct:lowWindow 6 5 939524096 134217728=numeral:=by
  rw [shared_low 6 5 5 939524096 134217728 (by decide) (by decide)];exact RunSlice86x7RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x7LeftLow
