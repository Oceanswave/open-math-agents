import CanonicalAreaMilestones
import LockSeedTo567
import LockSeedTo1494
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area235 : areaThrough 235:=area_step (a:=187) area203 locked203 (by decide +kernel) (by decide +kernel)
theorem area270 : areaThrough 270:=area_step (a:=219) area235 locked235 (by decide +kernel) (by decide +kernel)
theorem area309 : areaThrough 309:=area_step (a:=254) area270 locked270 (by decide +kernel) (by decide +kernel)
theorem area351 : areaThrough 351:=area_step (a:=293) area309 locked309 (by decide +kernel) (by decide +kernel)
theorem area398 : areaThrough 398:=area_step (a:=335) area351 locked351 (by decide +kernel) (by decide +kernel)
theorem area449 : areaThrough 449:=area_step (a:=382) area398 locked398 (by decide +kernel) (by decide +kernel)
theorem area505 : areaThrough 505:=area_step (a:=433) area449 locked449 (by decide +kernel) (by decide +kernel)
theorem area567 : areaThrough 567:=area_step (a:=489) area505 locked505 (by decide +kernel) (by decide +kernel)
theorem area635 : areaThrough 635:=area_step (a:=551) area567 locked567 (by decide +kernel) (by decide +kernel)
theorem area710 : areaThrough 710:=area_step (a:=619) area635 locked635 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
