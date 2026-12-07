import SignedAreaTo1548192
import LockJumpTo2000005
import LockJumpTo2200005
import LockJumpTo2420005
import LockJumpTo2662005
import LockJumpTo2928205
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area1703011 : areaThrough 1703011:=area_step (a:=1548176) area1548192 locked1548192 (by decide +kernel) (by decide +kernel)
theorem area1873312 : areaThrough 1873312:=area_step (a:=1702995) area1703011 locked1703011 (by decide +kernel) (by decide +kernel)
theorem area2000005 : areaThrough 2000005:=area_step (a:=1873296) area1873312 locked1873312 (by decide +kernel) (by decide +kernel)
theorem area2200005 : areaThrough 2200005:=area_step (a:=1999989) area2000005 locked2000005 (by decide +kernel) (by decide +kernel)
theorem area2420005 : areaThrough 2420005:=area_step (a:=2199989) area2200005 locked2200005 (by decide +kernel) (by decide +kernel)
theorem area2662005 : areaThrough 2662005:=area_step (a:=2419989) area2420005 locked2420005 (by decide +kernel) (by decide +kernel)
theorem area2928205 : areaThrough 2928205:=area_step (a:=2661989) area2662005 locked2662005 (by decide +kernel) (by decide +kernel)
theorem area3000000 : areaThrough 3000000:=area_step (a:=2928189) area2928205 locked2928205 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
