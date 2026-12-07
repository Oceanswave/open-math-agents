import SemiBand150001x41x738w12
import SemiBand150001x41x750w13
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x738w25 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 5905≤q) (hi : q<6105) : SquareGoal (41*q) := by
  by_cases h : q<6001
  · exact semi150001x41x738w12 qp qm lt mod lo h
  · exact semi150001x41x750w13 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
