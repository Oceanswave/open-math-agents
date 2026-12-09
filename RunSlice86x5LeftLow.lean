import BoundaryWindowSharing
import RunSlice85x5LeftLow
namespace FourthKernel.RunStatistics.RunSlice86x5LeftLow
noncomputable def numeral:ℕ:=RunSlice85x5LeftLow.numeral
theorem correct:lowWindow 5 4 671088640 134217728=numeral:=by
  rw [shared_low 5 4 4 671088640 134217728 (by decide) (by decide)];exact RunSlice85x5LeftLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x5LeftLow
