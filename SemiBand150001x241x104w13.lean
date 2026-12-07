import SemiBand150001x241x104w6
import SemiBand150001x241x110w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x241x104w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 833≤q) (hi : q<937) : SquareGoal (241*q) := by
  by_cases h : q<881
  · exact semi150001x241x104w6 qp qm lt mod lo h
  · exact semi150001x241x110w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
