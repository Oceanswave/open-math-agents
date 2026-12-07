import SemiBand150001x401x51w6
import SemiBand150001x401x57w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x401x51w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 401<q) (mod : (401*q)%16=1) (lo : 409≤q) (hi : q<513) : SquareGoal (401*q) := by
  by_cases h : q<457
  · exact semi150001x401x51w6 qp qm lt mod lo h
  · exact semi150001x401x57w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
