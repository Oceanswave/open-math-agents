import SemiBand150001x113x166
import SemiBand150001x113x230
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x113 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 150001≤113*q) (hi : 113*q<250001) : SquareGoal (113*q) := by
  by_cases h166 : q<1841
  · exact semi150001x113x166 qp qm lt mod (by clear mod;omega) h166
  exact semi150001x113x230 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
