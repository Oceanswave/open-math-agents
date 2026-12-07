import SemiBand150001x97x242w8
import SemiBand150001x97x250w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x97x242w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 1937≤q) (hi : q<2065) : SquareGoal (97*q) := by
  by_cases h : q<2001
  · exact semi150001x97x242w8 qp qm lt mod lo h
  · exact semi150001x97x250w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
