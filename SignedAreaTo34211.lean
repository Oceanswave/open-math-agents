import SignedAreaTo13192
import LockJumpTo21244
import LockJumpTo55095
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area14511 : areaThrough 14511:=area_step (a:=13176) area13192 locked13192 (by decide +kernel) (by decide +kernel)
theorem area15962 : areaThrough 15962:=area_step (a:=14495) area14511 locked14511 (by decide +kernel) (by decide +kernel)
theorem area17558 : areaThrough 17558:=area_step (a:=15946) area15962 locked15962 (by decide +kernel) (by decide +kernel)
theorem area19313 : areaThrough 19313:=area_step (a:=17542) area17558 locked17558 (by decide +kernel) (by decide +kernel)
theorem area21244 : areaThrough 21244:=area_step (a:=19297) area19313 locked19313 (by decide +kernel) (by decide +kernel)
theorem area23368 : areaThrough 23368:=area_step (a:=21228) area21244 locked21244 (by decide +kernel) (by decide +kernel)
theorem area25704 : areaThrough 25704:=area_step (a:=23352) area23368 locked23368 (by decide +kernel) (by decide +kernel)
theorem area28274 : areaThrough 28274:=area_step (a:=25688) area25704 locked25704 (by decide +kernel) (by decide +kernel)
theorem area31101 : areaThrough 31101:=area_step (a:=28258) area28274 locked28274 (by decide +kernel) (by decide +kernel)
theorem area34211 : areaThrough 34211:=area_step (a:=31085) area31101 locked31101 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
