import SemiBand150001x449x57w6
import SemiBand150001x449x63w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x449x57 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 449<q) (mod : (449*q)%16=1) (lo : 457≤q) (hi : q<561) : SquareGoal (449*q) := by
  by_cases h : q<505
  · exact semi150001x449x57w6 qp qm lt mod lo h
  · exact semi150001x449x63w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
