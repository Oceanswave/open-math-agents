import BoundaryWindowSharing
import RunSlice86x8RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x8LeftHigh
noncomputable def numeral:ℕ:=RunSlice86x8RightHigh.numeral
theorem correct:hiWindow 70 1073741824 134217728=numeral:=by
  exact RunSlice86x8RightHigh.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x8LeftHigh
