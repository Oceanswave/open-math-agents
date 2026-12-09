import BoundaryWindowSharing
import RunSlice86x5RightLow
namespace FourthKernel.RunStatistics.RunSlice87x5LeftLow
noncomputable def numeral:ℕ:=RunSlice86x5RightLow.numeral
theorem correct:lowWindow 6 5 671088640 134217728=numeral:=by
  rw [shared_low 6 5 5 671088640 134217728 (by decide) (by decide)];exact RunSlice86x5RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x5LeftLow
