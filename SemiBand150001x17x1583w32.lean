import SemiBand150001x17x1583w16
import SemiBand150001x17x1599w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1583w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 12665≤q) (hi : q<12921) : SquareGoal (17*q) := by
  by_cases h : q<12793
  · exact semi150001x17x1583w16 qp qm lt mod lo h
  · exact semi150001x17x1599w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
