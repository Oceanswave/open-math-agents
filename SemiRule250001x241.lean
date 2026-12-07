import SemiBand250001x241x130
import SemiBand250001x241x258
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x241 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 250001≤241*q) (hi : 241*q<500001) : SquareGoal (241*q) := by
  by_cases h130 : q<2065
  · exact semi250001x241x130 qp qm lt mod (by clear mod;omega) h130
  exact semi250001x241x258 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
