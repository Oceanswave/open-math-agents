import SemiBand150001x17x1231w8
import SemiBand150001x17x1239w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1231w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 9849≤q) (hi : q<9977) : SquareGoal (17*q) := by
  by_cases h : q<9913
  · exact semi150001x17x1231w8 qp qm lt mod lo h
  · exact semi150001x17x1239w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
