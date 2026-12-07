import SemiBand150001x353x71w9
import SemiBand150001x353x80w9
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x353x71w18 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 569≤q) (hi : q<713) : SquareGoal (353*q) := by
  by_cases h : q<641
  · exact semi150001x353x71w9 qp qm lt mod lo h
  · exact semi150001x353x80w9 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
