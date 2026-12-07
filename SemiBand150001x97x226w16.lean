import SemiBand150001x97x226w8
import SemiBand150001x97x234w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x97x226w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 1809≤q) (hi : q<1937) : SquareGoal (97*q) := by
  by_cases h : q<1873
  · exact semi150001x97x226w8 qp qm lt mod lo h
  · exact semi150001x97x234w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
