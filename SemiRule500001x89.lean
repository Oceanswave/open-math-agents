import SemiBand500001x89x703
import SemiBand500001x89x959
import SemiBand500001x89x1215
import SemiBand500001x89x1471
import SemiBand500001x89x1727
import SemiBand500001x89x1983
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x89 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 500001≤89*q) (hi : 89*q<1520417) : SquareGoal (89*q) := by
  by_cases h703 : q<7673
  · exact semi500001x89x703 qp qm lt mod (by omega) h703
  by_cases h959 : q<9721
  · exact semi500001x89x959 qp qm lt mod (by omega) h959
  by_cases h1215 : q<11769
  · exact semi500001x89x1215 qp qm lt mod (by omega) h1215
  by_cases h1471 : q<13817
  · exact semi500001x89x1471 qp qm lt mod (by omega) h1471
  by_cases h1727 : q<15865
  · exact semi500001x89x1727 qp qm lt mod (by omega) h1727
  exact semi500001x89x1983 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
