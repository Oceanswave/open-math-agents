import BoundaryWindowSharing
import RunSlice85x7LeftLow
namespace FourthKernel.RunStatistics.RunSlice86x7LeftLow
noncomputable def numeral:ℕ:=RunSlice85x7LeftLow.numeral
theorem correct:lowWindow 5 4 939524096 134217728=numeral:=by
  rw [shared_low 5 4 4 939524096 134217728 (by decide) (by decide)];exact RunSlice85x7LeftLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x7LeftLow
