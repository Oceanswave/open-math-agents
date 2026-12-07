import SemiBand150001x353x80w4
import SemiBand150001x353x84w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x353x80w9 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 641≤q) (hi : q<713) : SquareGoal (353*q) := by
  by_cases h : q<673
  · exact semi150001x353x80w4 qp qm lt mod lo h
  · exact semi150001x353x84w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
