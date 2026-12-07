import SemiBand500001x353x177
import SemiBand500001x353x433
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x353 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 500001≤353*q) (hi : 353*q<1520417) : SquareGoal (353*q) := by
  by_cases h177 : q<3465
  · exact semi500001x353x177 qp qm lt mod (by clear mod;omega) h177
  exact semi500001x353x433 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
