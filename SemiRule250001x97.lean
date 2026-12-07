import SemiBand250001x97x323
import SemiBand250001x97x451
import SemiBand250001x97x579
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x97 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 250001≤97*q) (hi : 97*q<500001) : SquareGoal (97*q) := by
  by_cases h323 : q<3609
  · exact semi250001x97x323 qp qm lt mod (by clear mod;omega) h323
  by_cases h451 : q<4633
  · exact semi250001x97x451 qp qm lt mod (by clear mod;omega) h451
  exact semi250001x97x579 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
