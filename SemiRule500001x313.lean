import SemiBand500001x313x200
import SemiBand500001x313x456
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x313 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 500001≤313*q) (hi : 313*q<1520417) : SquareGoal (313*q) := by
  by_cases h200 : q<3649
  · exact semi500001x313x200 qp qm lt mod (by clear mod;omega) h200
  exact semi500001x313x456 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
