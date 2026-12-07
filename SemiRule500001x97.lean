import SemiBand500001x97x645
import SemiBand500001x97x901
import SemiBand500001x97x1157
import SemiBand500001x97x1413
import SemiBand500001x97x1669
import SemiBand500001x97x1925
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x97 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 500001≤97*q) (hi : 97*q<1520417) : SquareGoal (97*q) := by
  by_cases h645 : q<7209
  · exact semi500001x97x645 qp qm lt mod (by omega) h645
  by_cases h901 : q<9257
  · exact semi500001x97x901 qp qm lt mod (by omega) h901
  by_cases h1157 : q<11305
  · exact semi500001x97x1157 qp qm lt mod (by omega) h1157
  by_cases h1413 : q<13353
  · exact semi500001x97x1413 qp qm lt mod (by omega) h1413
  by_cases h1669 : q<15401
  · exact semi500001x97x1669 qp qm lt mod (by omega) h1669
  exact semi500001x97x1925 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
