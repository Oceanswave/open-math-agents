import SemiBand150001x73x257
import SemiBand150001x73x321
import SemiBand150001x73x385
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x73 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 150001≤73*q) (hi : 73*q<250001) : SquareGoal (73*q) := by
  by_cases h257 : q<2569
  · exact semi150001x73x257 qp qm lt mod (by clear mod;omega) h257
  by_cases h321 : q<3081
  · exact semi150001x73x321 qp qm lt mod (by clear mod;omega) h321
  exact semi150001x73x385 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
