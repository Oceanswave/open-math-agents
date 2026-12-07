import SemiBand150001x137x201w13
import SemiBand150001x137x214w14
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x137x201 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1609≤q) (hi : q<1825) : SquareGoal (137*q) := by
  by_cases h : q<1713
  · exact semi150001x137x201w13 qp qm lt mod lo h
  · exact semi150001x137x214w14 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
