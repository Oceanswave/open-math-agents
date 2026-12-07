import SemiBand150001x457x58w5
import SemiBand150001x457x63w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x457x58 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 457<q) (mod : (457*q)%16=1) (lo : 465≤q) (hi : q<553) : SquareGoal (457*q) := by
  by_cases h : q<505
  · exact semi150001x457x58w5 qp qm lt mod lo h
  · exact semi150001x457x63w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
