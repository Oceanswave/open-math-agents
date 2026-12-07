import SemiBand500001x449x140
import SemiBand500001x449x396
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x449 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 449<q) (mod : (449*q)%16=1) (lo : 500001≤449*q) (hi : 449*q<1520417) : SquareGoal (449*q) := by
  by_cases h140 : q<3169
  · exact semi500001x449x140 qp qm lt mod (by clear mod;omega) h140
  exact semi500001x449x396 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
