import SemiBand500001x409x153
import SemiBand500001x409x409
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x409 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 409<q) (mod : (409*q)%16=1) (lo : 500001≤409*q) (hi : 409*q<1520417) : SquareGoal (409*q) := by
  by_cases h153 : q<3273
  · exact semi500001x409x153 qp qm lt mod (by clear mod;omega) h153
  exact semi500001x409x409 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
