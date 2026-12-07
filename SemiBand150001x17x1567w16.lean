import SemiBand150001x17x1567w8
import SemiBand150001x17x1575w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1567w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 12537≤q) (hi : q<12665) : SquareGoal (17*q) := by
  by_cases h : q<12601
  · exact semi150001x17x1567w8 qp qm lt mod lo h
  · exact semi150001x17x1575w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
