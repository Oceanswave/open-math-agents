import SemiBand150001x41x714w24
import SemiBand150001x41x738w25
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x714 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 5713≤q) (hi : q<6105) : SquareGoal (41*q) := by
  by_cases h : q<5905
  · exact semi150001x41x714w24 qp qm lt mod lo h
  · exact semi150001x41x738w25 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
