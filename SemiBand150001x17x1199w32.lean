import SemiBand150001x17x1199w16
import SemiBand150001x17x1215w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1199w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 9593≤q) (hi : q<9849) : SquareGoal (17*q) := by
  by_cases h : q<9721
  · exact semi150001x17x1199w16 qp qm lt mod lo h
  · exact semi150001x17x1215w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
