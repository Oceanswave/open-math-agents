import SemiBand150001x41x458
import SemiBand150001x41x522
import SemiBand150001x41x586
import SemiBand150001x41x650
import SemiBand150001x41x714
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x41 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 150001≤41*q) (hi : 41*q<250001) : SquareGoal (41*q) := by
  by_cases h458 : q<4177
  · exact semi150001x41x458 qp qm lt mod (by clear mod;omega) h458
  by_cases h522 : q<4689
  · exact semi150001x41x522 qp qm lt mod (by clear mod;omega) h522
  by_cases h586 : q<5201
  · exact semi150001x41x586 qp qm lt mod (by clear mod;omega) h586
  by_cases h650 : q<5713
  · exact semi150001x41x650 qp qm lt mod (by clear mod;omega) h650
  exact semi150001x41x714 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
