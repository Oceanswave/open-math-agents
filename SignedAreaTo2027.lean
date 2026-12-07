import SignedAreaTo710
import LockSeedTo1494
import LockSeedTo3680
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem area793 : areaThrough 793:=area_step (a:=694) area710 locked710 (by decide +kernel) (by decide +kernel)
theorem area884 : areaThrough 884:=area_step (a:=777) area793 locked793 (by decide +kernel) (by decide +kernel)
theorem area984 : areaThrough 984:=area_step (a:=868) area884 locked884 (by decide +kernel) (by decide +kernel)
theorem area1094 : areaThrough 1094:=area_step (a:=968) area984 locked984 (by decide +kernel) (by decide +kernel)
theorem area1215 : areaThrough 1215:=area_step (a:=1078) area1094 locked1094 (by decide +kernel) (by decide +kernel)
theorem area1348 : areaThrough 1348:=area_step (a:=1199) area1215 locked1215 (by decide +kernel) (by decide +kernel)
theorem area1494 : areaThrough 1494:=area_step (a:=1332) area1348 locked1348 (by decide +kernel) (by decide +kernel)
theorem area1655 : areaThrough 1655:=area_step (a:=1478) area1494 locked1494 (by decide +kernel) (by decide +kernel)
theorem area1832 : areaThrough 1832:=area_step (a:=1639) area1655 locked1655 (by decide +kernel) (by decide +kernel)
theorem area2027 : areaThrough 2027:=area_step (a:=1816) area1832 locked1832 (by decide +kernel) (by decide +kernel)
end MinkowskiSeparation.Bisection
