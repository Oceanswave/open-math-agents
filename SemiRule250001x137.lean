import SemiBand250001x137x228
import SemiBand250001x137x356
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x137 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 250001≤137*q) (hi : 137*q<500001) : SquareGoal (137*q) := by
  by_cases h228 : q<2849
  · exact semi250001x137x228 qp qm lt mod (by clear mod;omega) h228
  exact semi250001x137x356 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
