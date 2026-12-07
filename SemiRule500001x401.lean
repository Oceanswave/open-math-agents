import SemiBand500001x401x156
import SemiBand500001x401x412
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x401 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 401<q) (mod : (401*q)%16=1) (lo : 500001≤401*q) (hi : 401*q<1520417) : SquareGoal (401*q) := by
  by_cases h156 : q<3297
  · exact semi500001x401x156 qp qm lt mod (by clear mod;omega) h156
  exact semi500001x401x412 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
