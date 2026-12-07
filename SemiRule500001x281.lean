import SemiBand500001x281x223
import SemiBand500001x281x479
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x281 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 500001≤281*q) (hi : 281*q<1520417) : SquareGoal (281*q) := by
  by_cases h223 : q<3833
  · exact semi500001x281x223 qp qm lt mod (by clear mod;omega) h223
  exact semi500001x281x479 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
