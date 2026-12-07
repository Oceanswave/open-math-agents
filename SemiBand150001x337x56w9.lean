import SemiBand150001x337x56w4
import SemiBand150001x337x60w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x337x56w9 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 449≤q) (hi : q<521) : SquareGoal (337*q) := by
  by_cases h : q<481
  · exact semi150001x337x56w4 qp qm lt mod lo h
  · exact semi150001x337x60w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
