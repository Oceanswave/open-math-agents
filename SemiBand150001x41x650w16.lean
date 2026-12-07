import SemiBand150001x41x650w8
import SemiBand150001x41x658w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x650w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 5201≤q) (hi : q<5329) : SquareGoal (41*q) := by
  by_cases h : q<5265
  · exact semi150001x41x650w8 qp qm lt mod lo h
  · exact semi150001x41x658w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
