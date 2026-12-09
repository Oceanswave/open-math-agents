import SplitBoundaryWindows
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice86x10RightLow
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (lowWindow 5 5 1342177280 75533244)
theorem correct:lowWindow 5 5 1342177280 75533244=numeral:=by decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x10RightLow
