import SemiBand500001x233x269
import SemiBand500001x233x525
import SemiBand500001x233x781
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x233 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 500001≤233*q) (hi : 233*q<1520417) : SquareGoal (233*q) := by
  by_cases h269 : q<4201
  · exact semi500001x233x269 qp qm lt mod (by clear mod;omega) h269
  by_cases h525 : q<6249
  · exact semi500001x233x525 qp qm lt mod (by clear mod;omega) h525
  exact semi500001x233x781 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
