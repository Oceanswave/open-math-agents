import SemiBand150001x337x83w5
import SemiBand150001x337x88w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x337x83w10 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 665≤q) (hi : q<745) : SquareGoal (337*q) := by
  by_cases h : q<705
  · exact semi150001x337x83w5 qp qm lt mod lo h
  · exact semi150001x337x88w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
