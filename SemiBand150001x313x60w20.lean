import SemiBand150001x313x60w10
import SemiBand150001x313x70w10
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x313x60w20 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 481≤q) (hi : q<641) : SquareGoal (313*q) := by
  by_cases h : q<561
  · exact semi150001x313x60w10 qp qm lt mod lo h
  · exact semi150001x313x70w10 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
