import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice87x8RightHigh
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (hiWindow 71 1073741824 134217728)
theorem correct:hiWindow 71 1073741824 134217728=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x8RightHigh
