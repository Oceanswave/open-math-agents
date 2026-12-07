import SemiBand250001x193x162
import SemiBand250001x193x290
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x193 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 250001≤193*q) (hi : 193*q<500001) : SquareGoal (193*q) := by
  by_cases h162 : q<2321
  · exact semi250001x193x162 qp qm lt mod (by clear mod;omega) h162
  exact semi250001x193x290 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
