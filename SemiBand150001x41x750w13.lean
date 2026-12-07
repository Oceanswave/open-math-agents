import SemiBand150001x41x750w6
import SemiBand150001x41x756w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x750w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 6001≤q) (hi : q<6105) : SquareGoal (41*q) := by
  by_cases h : q<6049
  · exact semi150001x41x750w6 qp qm lt mod lo h
  · exact semi150001x41x756w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
