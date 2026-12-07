import SemiBand150001x97x194
import SemiBand150001x97x258
import SemiBand150001x97x322
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x97 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 150001≤97*q) (hi : 97*q<250001) : SquareGoal (97*q) := by
  by_cases h194 : q<2065
  · exact semi150001x97x194 qp qm lt mod (by clear mod;omega) h194
  by_cases h258 : q<2577
  · exact semi150001x97x258 qp qm lt mod (by clear mod;omega) h258
  exact semi150001x97x322 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
