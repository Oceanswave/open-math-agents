import SemiBand150001x337x74w9
import SemiBand150001x337x83w10
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x337x74w19 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 593≤q) (hi : q<745) : SquareGoal (337*q) := by
  by_cases h : q<665
  · exact semi150001x337x74w9 qp qm lt mod lo h
  · exact semi150001x337x83w10 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
