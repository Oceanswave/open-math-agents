import SignedAreaTo2027
import LockSeedTo3680
import LockSeedTo8192
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area2241 : areaThrough 2241:=area_step (a:=2011) area2027 locked2027 (by decide +kernel) (by decide +kernel)
theorem area2477 : areaThrough 2477:=area_step (a:=2225) area2241 locked2241 (by decide +kernel) (by decide +kernel)
theorem area2736 : areaThrough 2736:=area_step (a:=2461) area2477 locked2477 (by decide +kernel) (by decide +kernel)
theorem area3021 : areaThrough 3021:=area_step (a:=2720) area2736 locked2736 (by decide +kernel) (by decide +kernel)
theorem area3335 : areaThrough 3335:=area_step (a:=3005) area3021 locked3021 (by decide +kernel) (by decide +kernel)
theorem area3680 : areaThrough 3680:=area_step (a:=3319) area3335 locked3335 (by decide +kernel) (by decide +kernel)
theorem area4060 : areaThrough 4060:=area_step (a:=3664) area3680 locked3680 (by decide +kernel) (by decide +kernel)
theorem area4478 : areaThrough 4478:=area_step (a:=4044) area4060 locked4060 (by decide +kernel) (by decide +kernel)
theorem area4937 : areaThrough 4937:=area_step (a:=4462) area4478 locked4478 (by decide +kernel) (by decide +kernel)
theorem area5442 : areaThrough 5442:=area_step (a:=4921) area4937 locked4937 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
