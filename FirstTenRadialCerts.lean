import PositiveTwist41
import RadialBlock73
import RadialBlock89
import RadialBlock137
import RadialBlock233
import RadialBlock241
import RadialBlock281
import RadialBlock313
import RadialBlock353
import RadialBlock401
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
theorem ten_real_positive {b:ℕ} [NeZero b] (member:b∈([41,73,89,137,233,241,281,313,353,401]:List ℕ)):
    0<(radialValue (jacChar b)).re:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact positive_twist_41
  · exact RadialBlock73.positive
  · exact RadialBlock89.positive
  · exact RadialBlock137.positive
  · exact RadialBlock233.positive
  · exact RadialBlock241.positive
  · exact RadialBlock281.positive
  · exact RadialBlock313.positive
  · exact RadialBlock353.positive
  · exact RadialBlock401.positive
theorem ten_twists_nonzero {b:ℕ} [NeZero b] (member:b∈([41,73,89,137,233,241,281,313,353,401]:List ℕ)):
    radialValue (jacChar b)≠0:=fun e=>by have h:=ten_real_positive member;rw [e] at h;exact (lt_irrefl _ h)
#print axioms ten_real_positive
#print axioms ten_twists_nonzero
end PowerfulEuclid.CoefficientGrowth.GaussianShells
