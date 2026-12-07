import SemiBand150001x17x1375w8
import SemiBand150001x17x1383w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1375w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 11001≤q) (hi : q<11129) : SquareGoal (17*q) := by
  by_cases h : q<11065
  · exact semi150001x17x1375w8 qp qm lt mod lo h
  · exact semi150001x17x1383w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
