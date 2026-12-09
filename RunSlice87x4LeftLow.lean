import BoundaryWindowSharing
import RunSlice86x4RightLow
namespace FourthKernel.RunStatistics.RunSlice87x4LeftLow
noncomputable def numeral:ℕ:=RunSlice86x4RightLow.numeral
theorem correct:lowWindow 6 5 536870912 134217728=numeral:=by
  rw [shared_low 6 5 5 536870912 134217728 (by decide) (by decide)];exact RunSlice86x4RightLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x4LeftLow
