import SemiBand150001x337x56w18
import SemiBand150001x337x74w19
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x337x56 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 449≤q) (hi : q<745) : SquareGoal (337*q) := by
  by_cases h : q<593
  · exact semi150001x337x56w18 qp qm lt mod lo h
  · exact semi150001x337x74w19 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
