import SemiBand150001x313x60w5
import SemiBand150001x313x65w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x313x60w10 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 481≤q) (hi : q<561) : SquareGoal (313*q) := by
  by_cases h : q<521
  · exact semi150001x313x60w5 qp qm lt mod lo h
  · exact semi150001x313x65w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
