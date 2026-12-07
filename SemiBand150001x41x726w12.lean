import SemiBand150001x41x726w6
import SemiBand150001x41x732w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x726w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 5809≤q) (hi : q<5905) : SquareGoal (41*q) := by
  by_cases h : q<5857
  · exact semi150001x41x726w6 qp qm lt mod lo h
  · exact semi150001x41x732w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
