import SemiBand150001x409x64w6
import SemiBand150001x409x70w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x409x64w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 409<q) (mod : (409*q)%16=1) (lo : 513≤q) (hi : q<617) : SquareGoal (409*q) := by
  by_cases h : q<561
  · exact semi150001x409x64w6 qp qm lt mod lo h
  · exact semi150001x409x70w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
