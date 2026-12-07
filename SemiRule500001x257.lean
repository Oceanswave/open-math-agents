import SemiBand500001x257x244
import SemiBand500001x257x500
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x257 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 500001≤257*q) (hi : 257*q<1520417) : SquareGoal (257*q) := by
  by_cases h244 : q<4001
  · exact semi500001x257x244 qp qm lt mod (by clear mod;omega) h244
  exact semi500001x257x500 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
