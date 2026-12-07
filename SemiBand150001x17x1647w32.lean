import SemiBand150001x17x1647w16
import SemiBand150001x17x1663w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1647w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 13177≤q) (hi : q<13433) : SquareGoal (17*q) := by
  by_cases h : q<13305
  · exact semi150001x17x1647w16 qp qm lt mod lo h
  · exact semi150001x17x1663w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
