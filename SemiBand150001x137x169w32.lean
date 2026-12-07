import SemiBand150001x137x169w16
import SemiBand150001x137x185w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x137x169w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1353≤q) (hi : q<1609) : SquareGoal (137*q) := by
  by_cases h : q<1481
  · exact semi150001x137x169w16 qp qm lt mod lo h
  · exact semi150001x137x185w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
