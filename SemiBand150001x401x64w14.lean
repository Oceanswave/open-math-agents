import SemiBand150001x401x64w7
import SemiBand150001x401x71w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x401x64w14 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 401<q) (mod : (401*q)%16=1) (lo : 513≤q) (hi : q<625) : SquareGoal (401*q) := by
  by_cases h : q<569
  · exact semi150001x401x64w7 qp qm lt mod lo h
  · exact semi150001x401x71w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
