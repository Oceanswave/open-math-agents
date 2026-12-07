import SemiBand150001x97x258w32
import SemiBand150001x97x290w32
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x97x258 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 2065≤q) (hi : q<2577) : SquareGoal (97*q) := by
  by_cases h : q<2321
  · exact semi150001x97x258w32 qp qm lt mod lo h
  · exact semi150001x97x290w32 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
