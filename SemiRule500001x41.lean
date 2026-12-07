import SemiBand500001x41x1525
import SemiBand500001x41x1781
import SemiBand500001x41x2037
import SemiBand500001x41x2293
import SemiBand500001x41x2549
import SemiBand500001x41x2805
import SemiBand500001x41x3061
import SemiBand500001x41x3317
import SemiBand500001x41x3573
import SemiBand500001x41x3829
import SemiBand500001x41x4085
import SemiBand500001x41x4341
import SemiBand500001x41x4597
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x41 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 500001≤41*q) (hi : 41*q<1520417) : SquareGoal (41*q) := by
  by_cases h1525 : q<14249
  · exact semi500001x41x1525 qp qm lt mod (by omega) h1525
  by_cases h1781 : q<16297
  · exact semi500001x41x1781 qp qm lt mod (by omega) h1781
  by_cases h2037 : q<18345
  · exact semi500001x41x2037 qp qm lt mod (by omega) h2037
  by_cases h2293 : q<20393
  · exact semi500001x41x2293 qp qm lt mod (by omega) h2293
  by_cases h2549 : q<22441
  · exact semi500001x41x2549 qp qm lt mod (by omega) h2549
  by_cases h2805 : q<24489
  · exact semi500001x41x2805 qp qm lt mod (by omega) h2805
  by_cases h3061 : q<26537
  · exact semi500001x41x3061 qp qm lt mod (by omega) h3061
  by_cases h3317 : q<28585
  · exact semi500001x41x3317 qp qm lt mod (by omega) h3317
  by_cases h3573 : q<30633
  · exact semi500001x41x3573 qp qm lt mod (by omega) h3573
  by_cases h3829 : q<32681
  · exact semi500001x41x3829 qp qm lt mod (by omega) h3829
  by_cases h4085 : q<34729
  · exact semi500001x41x4085 qp qm lt mod (by omega) h4085
  by_cases h4341 : q<36777
  · exact semi500001x41x4341 qp qm lt mod (by omega) h4341
  exact semi500001x41x4597 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
