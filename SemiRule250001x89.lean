import SemiBand250001x89x351
import SemiBand250001x89x479
import SemiBand250001x89x607
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x89 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 250001≤89*q) (hi : 89*q<500001) : SquareGoal (89*q) := by
  by_cases h351 : q<3833
  · exact semi250001x89x351 qp qm lt mod (by clear mod;omega) h351
  by_cases h479 : q<4857
  · exact semi250001x89x479 qp qm lt mod (by clear mod;omega) h479
  exact semi250001x89x607 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
