import SemiBand150001x241x117w6
import SemiBand150001x241x123w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x241x117w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 937≤q) (hi : q<1041) : SquareGoal (241*q) := by
  by_cases h : q<985
  · exact semi150001x241x117w6 qp qm lt mod lo h
  · exact semi150001x241x123w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
