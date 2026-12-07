import SemiBand150001x233x81w13
import SemiBand150001x233x94w13
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x233x81w26 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 649≤q) (hi : q<857) : SquareGoal (233*q) := by
  by_cases h : q<753
  · exact semi150001x233x81w13 qp qm lt mod lo h
  · exact semi150001x233x94w13 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
