import LockJumpTo6050000
import GapJump6655000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem locked6655000:Locked cell6655000:=lock locked6050000 capture6655000.1 (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
