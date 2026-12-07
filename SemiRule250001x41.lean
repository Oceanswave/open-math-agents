import SemiBand250001x41x763
import SemiBand250001x41x891
import SemiBand250001x41x1019
import SemiBand250001x41x1147
import SemiBand250001x41x1275
import SemiBand250001x41x1403
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x41 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 250001≤41*q) (hi : 41*q<500001) : SquareGoal (41*q) := by
  by_cases h763 : q<7129
  · exact semi250001x41x763 qp qm lt mod (by clear mod;omega) h763
  by_cases h891 : q<8153
  · exact semi250001x41x891 qp qm lt mod (by clear mod;omega) h891
  by_cases h1019 : q<9177
  · exact semi250001x41x1019 qp qm lt mod (by clear mod;omega) h1019
  by_cases h1147 : q<10201
  · exact semi250001x41x1147 qp qm lt mod (by clear mod;omega) h1147
  by_cases h1275 : q<11225
  · exact semi250001x41x1275 qp qm lt mod (by clear mod;omega) h1275
  exact semi250001x41x1403 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
