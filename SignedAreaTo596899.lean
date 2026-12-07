import SignedAreaTo230133
import LockJumpTo370629
import LockJumpTo961308
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area253146 : areaThrough 253146:=area_step (a:=230117) area230133 locked230133 (by decide +kernel) (by decide +kernel)
theorem area278460 : areaThrough 278460:=area_step (a:=253130) area253146 locked253146 (by decide +kernel) (by decide +kernel)
theorem area306306 : areaThrough 306306:=area_step (a:=278444) area278460 locked278460 (by decide +kernel) (by decide +kernel)
theorem area336936 : areaThrough 336936:=area_step (a:=306290) area306306 locked306306 (by decide +kernel) (by decide +kernel)
theorem area370629 : areaThrough 370629:=area_step (a:=336920) area336936 locked336936 (by decide +kernel) (by decide +kernel)
theorem area407691 : areaThrough 407691:=area_step (a:=370613) area370629 locked370629 (by decide +kernel) (by decide +kernel)
theorem area448460 : areaThrough 448460:=area_step (a:=407675) area407691 locked407691 (by decide +kernel) (by decide +kernel)
theorem area493306 : areaThrough 493306:=area_step (a:=448444) area448460 locked448460 (by decide +kernel) (by decide +kernel)
theorem area542636 : areaThrough 542636:=area_step (a:=493290) area493306 locked493306 (by decide +kernel) (by decide +kernel)
theorem area596899 : areaThrough 596899:=area_step (a:=542620) area542636 locked542636 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
