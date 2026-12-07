import SemiBand150001x313x60w20
import SemiBand150001x313x80w20
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x313x60 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 481≤q) (hi : q<801) : SquareGoal (313*q) := by
  by_cases h : q<641
  · exact semi150001x313x60w20 qp qm lt mod lo h
  · exact semi150001x313x80w20 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
