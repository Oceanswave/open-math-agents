import FiveMillionSignedArea
import TenMillionSignedScan
open private MinkowskiSeparation.Bisection.linear_window from SharpAreaWindow
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem area5500000:areaThrough 5500000:=area_step (a:=4999984) area5000000 locked5000000 (by decide +kernel) (by decide +kernel)
theorem area6050000:areaThrough 6050000:=area_step (a:=5499984) area5500000 locked5500000 (by decide +kernel) (by decide +kernel)
theorem area6655000:areaThrough 6655000:=area_step (a:=6049984) area6050000 locked6050000 (by decide +kernel) (by decide +kernel)
theorem area7320500:areaThrough 7320500:=area_step (a:=6654984) area6655000 locked6655000 (by decide +kernel) (by decide +kernel)
theorem area8052550:areaThrough 8052550:=area_step (a:=7320484) area7320500 locked7320500 (by decide +kernel) (by decide +kernel)
theorem area8857805:areaThrough 8857805:=area_step (a:=8052534) area8052550 locked8052550 (by decide +kernel) (by decide +kernel)
theorem area9743585:areaThrough 9743585:=area_step (a:=8857789) area8857805 locked8857805 (by decide +kernel) (by decide +kernel)
theorem area10000000:areaThrough 10000000:=area_step (a:=9743569) area9743585 locked9743585 (by decide +kernel) (by decide +kernel)
theorem area11432461:areaThrough 11432461:=area_step (a:=9999984) area10000000 locked10000000 (by decide +kernel) (by decide +kernel)
theorem area11432481:areaThrough 11432481:=MinkowskiSeparation.Bisection.linear_window (a:=9999984) (T:=1432462) locked10000000 (by decide +kernel) area11432461 (by decide) (by decide) (by decide +kernel)
#print axioms area11432481
end MinkowskiSeparation.Bisection
