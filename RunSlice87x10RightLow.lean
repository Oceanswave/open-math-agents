import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice87x10RightLow
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (lowWindow 6 6 1342177280 75533244)
theorem correct:lowWindow 6 6 1342177280 75533244=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice87x10RightLow
