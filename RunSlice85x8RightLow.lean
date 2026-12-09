import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice85x8RightLow
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (lowWindow 4 3 1073741824 67108864)
theorem correct:lowWindow 4 3 1073741824 67108864=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice85x8RightLow
