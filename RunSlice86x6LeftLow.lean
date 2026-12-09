import BoundaryWindowSharing
import RunSlice85x6LeftLow
namespace FourthKernel.RunStatistics.RunSlice86x6LeftLow
noncomputable def numeral:ℕ:=RunSlice85x6LeftLow.numeral
theorem correct:lowWindow 5 4 805306368 134217728=numeral:=by
  rw [shared_low 5 4 4 805306368 134217728 (by decide) (by decide)];exact RunSlice85x6LeftLow.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x6LeftLow
