import SignedAreaTo3000000
import CanonicalAreaCriterion
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem den_min_step (a:ℕ):
    min (registers a).1 (registers a).2.1 ≤ min (registers (a+1)).1 (registers (a+1)).2.1:=by
  obtain ⟨b,d⟩:=den_positive a
  change _ ≤ min (next (registers a)).1 (next (registers a)).2.1
  unfold next;split <;> dsimp only [left,right] <;> omega

theorem denProduct_linear (a t:ℕ):
    denProduct a+(t:ℤ)*(min (registers a).1 (registers a).2.1)^2 ≤ denProduct (a+t):=by
  let M:=min (registers a).1 (registers a).2.1
  have mpos:0 ≤ M:=le_min (den_positive a).1.le (den_positive a).2.le
  induction t with
  | zero=>simp
  | succ t ih=>
    have mono:Monotone (fun k=>min (registers k).1 (registers k).2.1):=monotone_nat_of_le_succ den_min_step
    have small:M ≤ min (registers (a+t)).1 (registers (a+t)).2.1:=mono (by omega : a ≤ a+t)
    have sb:=small.trans (min_le_left ..)
    have sd:=small.trans (min_le_right ..)
    have b2:=pow_le_pow_left₀ mpos sb 2
    have d2:=pow_le_pow_left₀ mpos sd 2
    change denProduct a+(t:ℤ)*M^2 ≤ (registers (a+t)).1*(registers (a+t)).2.1 at ih
    change denProduct a+((t+1:ℕ):ℤ)*M^2 ≤ (next (registers (a+t))).1*(next (registers (a+t))).2.1
    unfold next
    split <;> dsimp only [left,right] <;> push_cast <;> nlinarith only [ih,b2,d2]

theorem area3429734 : areaThrough 3429734:=area_step (a:=2999984) area3000000 locked3000000 (by decide +kernel) (by decide +kernel)

#print axioms denProduct_linear
#print axioms area3429734
end MinkowskiSeparation.Bisection
