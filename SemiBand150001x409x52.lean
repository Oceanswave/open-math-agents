import SemiBand150001x409x52w12
import SemiBand150001x409x64w13
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x409x52 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 409<q) (mod : (409*q)%16=1) (lo : 417≤q) (hi : q<617) : SquareGoal (409*q) := by
  by_cases h : q<513
  · exact semi150001x409x52w12 qp qm lt mod lo h
  · exact semi150001x409x64w13 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
