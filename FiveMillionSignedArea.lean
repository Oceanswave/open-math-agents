import SharpAreaWindow
import FiveMillionSignedScan
open private MinkowskiSeparation.Bisection.linear_window from SharpAreaWindow
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem area3300000 : areaThrough 3300000:=area_step (a:=2999984) area3000000 locked3000000 (by decide +kernel) (by decide +kernel)
theorem area3630000 : areaThrough 3630000:=area_step (a:=3299984) area3300000 locked3300000 (by decide +kernel) (by decide +kernel)
theorem area3993000 : areaThrough 3993000:=area_step (a:=3629984) area3630000 locked3630000 (by decide +kernel) (by decide +kernel)
theorem area4392300 : areaThrough 4392300:=area_step (a:=3992984) area3993000 locked3993000 (by decide +kernel) (by decide +kernel)
theorem area4831530 : areaThrough 4831530:=area_step (a:=4392284) area4392300 locked4392300 (by decide +kernel) (by decide +kernel)
theorem area5000000 : areaThrough 5000000:=area_step (a:=4831514) area4831530 locked4831530 (by decide +kernel) (by decide +kernel)
theorem area5715785 : areaThrough 5715785:=area_step (a:=4999984) area5000000 locked5000000 (by decide +kernel) (by decide +kernel)
theorem area5715804 : areaThrough 5715804:=MinkowskiSeparation.Bisection.linear_window (a:=4999984) (T:=715786) locked5000000 (by decide +kernel) area5715785 (by decide) (by decide) (by decide +kernel)
theorem five_of_later_area_five (later:∀ n:ℕ,5715804 < 16+n → 6*(2:ℤ)^(16+n) < denProduct n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_canonical_area
  intro n _
  by_cases h:16+n ≤ 5715804
  · exact area5715804 n h
  · exact later n (by omega)
#print axioms area5715804
#print axioms five_of_later_area_five
end MinkowskiSeparation.Bisection
