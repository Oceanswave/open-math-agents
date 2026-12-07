import SemiBand150001x313x90w5
import SemiBand150001x313x95w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x313x90w10 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 721≤q) (hi : q<801) : SquareGoal (313*q) := by
  by_cases h : q<761
  · exact semi150001x313x90w5 qp qm lt mod lo h
  · exact semi150001x313x95w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
