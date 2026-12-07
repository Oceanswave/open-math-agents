import SemiBand150001x89x211
import SemiBand150001x89x275
import SemiBand150001x89x339
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x89 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 150001≤89*q) (hi : 89*q<250001) : SquareGoal (89*q) := by
  by_cases h211 : q<2201
  · exact semi150001x89x211 qp qm lt mod (by clear mod;omega) h211
  by_cases h275 : q<2713
  · exact semi150001x89x275 qp qm lt mod (by clear mod;omega) h275
  exact semi150001x89x339 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
