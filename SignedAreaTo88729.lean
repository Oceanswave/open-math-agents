import SignedAreaTo34211
import LockJumpTo55095
import LockJumpTo142896
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area37632 : areaThrough 37632:=area_step (a:=34195) area34211 locked34211 (by decide +kernel) (by decide +kernel)
theorem area41395 : areaThrough 41395:=area_step (a:=37616) area37632 locked37632 (by decide +kernel) (by decide +kernel)
theorem area45534 : areaThrough 45534:=area_step (a:=41379) area41395 locked41395 (by decide +kernel) (by decide +kernel)
theorem area50087 : areaThrough 50087:=area_step (a:=45518) area45534 locked45534 (by decide +kernel) (by decide +kernel)
theorem area55095 : areaThrough 55095:=area_step (a:=50071) area50087 locked50087 (by decide +kernel) (by decide +kernel)
theorem area60604 : areaThrough 60604:=area_step (a:=55079) area55095 locked55095 (by decide +kernel) (by decide +kernel)
theorem area66664 : areaThrough 66664:=area_step (a:=60588) area60604 locked60604 (by decide +kernel) (by decide +kernel)
theorem area73330 : areaThrough 73330:=area_step (a:=66648) area66664 locked66664 (by decide +kernel) (by decide +kernel)
theorem area80663 : areaThrough 80663:=area_step (a:=73314) area73330 locked73330 (by decide +kernel) (by decide +kernel)
theorem area88729 : areaThrough 88729:=area_step (a:=80647) area80663 locked80663 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
