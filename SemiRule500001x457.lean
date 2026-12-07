import SemiBand500001x457x137
import SemiBand500001x457x393
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x457 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 457<q) (mod : (457*q)%16=1) (lo : 500001≤457*q) (hi : 457*q<1520417) : SquareGoal (457*q) := by
  by_cases h137 : q<3145
  · exact semi500001x457x137 qp qm lt mod (by clear mod;omega) h137
  exact semi500001x457x393 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
