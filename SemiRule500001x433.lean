import SemiBand500001x433x145
import SemiBand500001x433x401
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x433 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 433<q) (mod : (433*q)%16=1) (lo : 500001≤433*q) (hi : 433*q<1520417) : SquareGoal (433*q) := by
  by_cases h145 : q<3209
  · exact semi500001x433x145 qp qm lt mod (by clear mod;omega) h145
  exact semi500001x433x401 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
