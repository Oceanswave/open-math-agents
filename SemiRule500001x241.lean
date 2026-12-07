import SemiBand500001x241x260
import SemiBand500001x241x516
import SemiBand500001x241x772
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x241 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 500001≤241*q) (hi : 241*q<1520417) : SquareGoal (241*q) := by
  by_cases h260 : q<4129
  · exact semi500001x241x260 qp qm lt mod (by clear mod;omega) h260
  by_cases h516 : q<6177
  · exact semi500001x241x516 qp qm lt mod (by clear mod;omega) h516
  exact semi500001x241x772 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
