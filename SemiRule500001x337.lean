import SemiBand500001x337x186
import SemiBand500001x337x442
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x337 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 500001≤337*q) (hi : 337*q<1520417) : SquareGoal (337*q) := by
  by_cases h186 : q<3537
  · exact semi500001x337x186 qp qm lt mod (by clear mod;omega) h186
  exact semi500001x337x442 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
