import SemiBand150001x353x53w18
import SemiBand150001x353x71w18
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x353x53 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 425≤q) (hi : q<713) : SquareGoal (353*q) := by
  by_cases h : q<569
  · exact semi150001x353x53w18 qp qm lt mod lo h
  · exact semi150001x353x71w18 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
