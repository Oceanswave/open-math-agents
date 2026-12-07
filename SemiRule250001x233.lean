import SemiBand250001x233x134
import SemiBand250001x233x262
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x233 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 250001≤233*q) (hi : 233*q<500001) : SquareGoal (233*q) := by
  by_cases h134 : q<2097
  · exact semi250001x233x134 qp qm lt mod (by clear mod;omega) h134
  exact semi250001x233x262 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
