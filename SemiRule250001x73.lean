import SemiBand250001x73x428
import SemiBand250001x73x556
import SemiBand250001x73x684
import SemiBand250001x73x812
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x73 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 250001≤73*q) (hi : 73*q<500001) : SquareGoal (73*q) := by
  by_cases h428 : q<4449
  · exact semi250001x73x428 qp qm lt mod (by clear mod;omega) h428
  by_cases h556 : q<5473
  · exact semi250001x73x556 qp qm lt mod (by clear mod;omega) h556
  by_cases h684 : q<6497
  · exact semi250001x73x684 qp qm lt mod (by clear mod;omega) h684
  exact semi250001x73x812 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
