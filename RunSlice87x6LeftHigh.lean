import BoundaryWindowSharing
import RunSlice86x6RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x6LeftHigh
noncomputable def numeral:ℕ:=RunSlice86x6RightHigh.numeral
theorem correct:hiWindow 70 805306368 134217728=numeral:=by
  exact RunSlice86x6RightHigh.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x6LeftHigh
