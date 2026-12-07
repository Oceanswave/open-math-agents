import SemiBand250001x113x277
import SemiBand250001x113x405
import SemiBand250001x113x533
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x113 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 250001≤113*q) (hi : 113*q<500001) : SquareGoal (113*q) := by
  by_cases h277 : q<3241
  · exact semi250001x113x277 qp qm lt mod (by clear mod;omega) h277
  by_cases h405 : q<4265
  · exact semi250001x113x405 qp qm lt mod (by clear mod;omega) h405
  exact semi250001x113x533 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
