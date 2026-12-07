import SemiBand150001x97x194w16
import SemiBand150001x97x210w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x97x194w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 1553≤q) (hi : q<1809) : SquareGoal (97*q) := by
  by_cases h : q<1681
  · exact semi150001x97x194w16 qp qm lt mod lo h
  · exact semi150001x97x210w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
