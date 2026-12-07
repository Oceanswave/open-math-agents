import ConsecutiveLocks1407448
import LockJumpTo2000005
import LockJumpTo2200005
import LockJumpTo2420005
import LockJumpTo2662005
import LockJumpTo2928205
import LockJumpTo3000000
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem through1548192 : through 1548192:=through_step through1407448 locked1407448 locked1548192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through1703011 : through 1703011:=through_step through1548192 locked1548192 locked1703011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through1873312 : through 1873312:=through_step through1703011 locked1703011 locked1873312 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through2000005 : through 2000005:=through_step through1873312 locked1873312 locked2000005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through2200005 : through 2200005:=through_step through2000005 locked2000005 locked2200005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through2420005 : through 2420005:=through_step through2200005 locked2200005 locked2420005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through2662005 : through 2662005:=through_step through2420005 locked2420005 locked2662005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through2928205 : through 2928205:=through_step through2662005 locked2662005 locked2928205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
theorem through3000000 : through 3000000:=through_step through2928205 locked2928205 locked3000000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
