import SemiBand150001x17x1743w16
import SemiBand150001x17x1759w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1743w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 13945≤q) (hi : q<14201) : SquareGoal (17*q) := by
  by_cases h : q<14073
  · exact semi150001x17x1743w16 qp qm lt mod lo h
  · exact semi150001x17x1759w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
