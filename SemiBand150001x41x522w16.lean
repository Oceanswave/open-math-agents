import SemiBand150001x41x522w8
import SemiBand150001x41x530w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x522w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 4177≤q) (hi : q<4305) : SquareGoal (41*q) := by
  by_cases h : q<4241
  · exact semi150001x41x522w8 qp qm lt mod lo h
  · exact semi150001x41x530w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
