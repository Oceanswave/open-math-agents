import SemiBand150001x17x1103
import SemiBand150001x17x1167
import SemiBand150001x17x1231
import SemiBand150001x17x1295
import SemiBand150001x17x1359
import SemiBand150001x17x1423
import SemiBand150001x17x1487
import SemiBand150001x17x1551
import SemiBand150001x17x1615
import SemiBand150001x17x1679
import SemiBand150001x17x1743
import SemiBand150001x17x1807
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x17 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 150001≤17*q) (hi : 17*q<250001) : SquareGoal (17*q) := by
  by_cases h1103 : q<9337
  · exact semi150001x17x1103 qp qm lt mod (by clear mod;omega) h1103
  by_cases h1167 : q<9849
  · exact semi150001x17x1167 qp qm lt mod (by clear mod;omega) h1167
  by_cases h1231 : q<10361
  · exact semi150001x17x1231 qp qm lt mod (by clear mod;omega) h1231
  by_cases h1295 : q<10873
  · exact semi150001x17x1295 qp qm lt mod (by clear mod;omega) h1295
  by_cases h1359 : q<11385
  · exact semi150001x17x1359 qp qm lt mod (by clear mod;omega) h1359
  by_cases h1423 : q<11897
  · exact semi150001x17x1423 qp qm lt mod (by clear mod;omega) h1423
  by_cases h1487 : q<12409
  · exact semi150001x17x1487 qp qm lt mod (by clear mod;omega) h1487
  by_cases h1551 : q<12921
  · exact semi150001x17x1551 qp qm lt mod (by clear mod;omega) h1551
  by_cases h1615 : q<13433
  · exact semi150001x17x1615 qp qm lt mod (by clear mod;omega) h1615
  by_cases h1679 : q<13945
  · exact semi150001x17x1679 qp qm lt mod (by clear mod;omega) h1679
  by_cases h1743 : q<14457
  · exact semi150001x17x1743 qp qm lt mod (by clear mod;omega) h1743
  exact semi150001x17x1807 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
