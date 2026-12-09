import BoundaryWindowSharing
import Mathlib.Tactic.Eval
namespace FourthKernel.RunStatistics.RunSlice86x9LeftLow
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
noncomputable def numeral:ℕ:=eval% (lowWindow 4 4 1207959552 134217728)
theorem correct:lowWindow 5 4 1207959552 134217728=numeral:=by
  rw [shared_low 5 4 4 1207959552 134217728 (by decide) (by decide)]
  decide +kernel
#print axioms correct
end FourthKernel.RunStatistics.RunSlice86x9LeftLow
