import SemiBand150001x353x71w4
import SemiBand150001x353x75w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x353x71w9 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 569≤q) (hi : q<641) : SquareGoal (353*q) := by
  by_cases h : q<601
  · exact semi150001x353x71w4 qp qm lt mod lo h
  · exact semi150001x353x75w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
