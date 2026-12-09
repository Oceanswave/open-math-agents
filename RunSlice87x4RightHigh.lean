import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice87x4RightHigh
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (hiWindow 71 536870912 134217728)
theorem correct:hiWindow 71 536870912 134217728=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x4RightHigh
