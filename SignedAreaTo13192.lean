import SignedAreaTo5442
import LockSeedTo8192
import LockJumpTo21244
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area5998 : areaThrough 5998:=area_step (a:=5426) area5442 locked5442 (by decide +kernel) (by decide +kernel)
theorem area6609 : areaThrough 6609:=area_step (a:=5982) area5998 locked5998 (by decide +kernel) (by decide +kernel)
theorem area7281 : areaThrough 7281:=area_step (a:=6593) area6609 locked6609 (by decide +kernel) (by decide +kernel)
theorem area8021 : areaThrough 8021:=area_step (a:=7265) area7281 locked7281 (by decide +kernel) (by decide +kernel)
theorem area8192 : areaThrough 8192:=area_step (a:=8005) area8021 locked8021 (by decide +kernel) (by decide +kernel)
theorem area9011 : areaThrough 9011:=area_step (a:=8176) area8192 locked8192 (by decide +kernel) (by decide +kernel)
theorem area9912 : areaThrough 9912:=area_step (a:=8995) area9011 locked9011 (by decide +kernel) (by decide +kernel)
theorem area10903 : areaThrough 10903:=area_step (a:=9896) area9912 locked9912 (by decide +kernel) (by decide +kernel)
theorem area11993 : areaThrough 11993:=area_step (a:=10887) area10903 locked10903 (by decide +kernel) (by decide +kernel)
theorem area13192 : areaThrough 13192:=area_step (a:=11977) area11993 locked11993 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
