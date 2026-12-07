import SemiBand150001x257x85w6
import SemiBand150001x257x91w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x257x85w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 681≤q) (hi : q<777) : SquareGoal (257*q) := by
  by_cases h : q<729
  · exact semi150001x257x85w6 qp qm lt mod lo h
  · exact semi150001x257x91w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
