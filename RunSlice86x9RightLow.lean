import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice86x9RightLow
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (lowWindow 5 5 1207959552 134217728)
theorem correct:lowWindow 5 5 1207959552 134217728=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x9RightLow
