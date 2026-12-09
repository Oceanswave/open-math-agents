import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice85x8RightHigh
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (hiWindow 68 1073741824 67108864)
theorem correct:hiWindow 68 1073741824 67108864=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice85x8RightHigh
