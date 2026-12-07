import SemiBand150001x137x201w6
import SemiBand150001x137x207w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x137x201w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1609≤q) (hi : q<1713) : SquareGoal (137*q) := by
  by_cases h : q<1657
  · exact semi150001x137x201w6 qp qm lt mod lo h
  · exact semi150001x137x207w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
