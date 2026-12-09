import BoundaryWindowSharing
import RunSlice86x4RightHigh
namespace FourthKernel.RunStatistics.RunSlice87x4LeftHigh
noncomputable def numeral:ℕ:=RunSlice86x4RightHigh.numeral
theorem correct:hiWindow 70 536870912 134217728=numeral:=by
  exact RunSlice86x4RightHigh.correct
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x4LeftHigh
