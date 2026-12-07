import SemiBand500001x73x857
import SemiBand500001x73x1113
import SemiBand500001x73x1369
import SemiBand500001x73x1625
import SemiBand500001x73x1881
import SemiBand500001x73x2137
import SemiBand500001x73x2393
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x73 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 500001≤73*q) (hi : 73*q<1520417) : SquareGoal (73*q) := by
  by_cases h857 : q<8905
  · exact semi500001x73x857 qp qm lt mod (by omega) h857
  by_cases h1113 : q<10953
  · exact semi500001x73x1113 qp qm lt mod (by omega) h1113
  by_cases h1369 : q<13001
  · exact semi500001x73x1369 qp qm lt mod (by omega) h1369
  by_cases h1625 : q<15049
  · exact semi500001x73x1625 qp qm lt mod (by omega) h1625
  by_cases h1881 : q<17097
  · exact semi500001x73x1881 qp qm lt mod (by omega) h1881
  by_cases h2137 : q<19145
  · exact semi500001x73x2137 qp qm lt mod (by omega) h2137
  exact semi500001x73x2393 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
