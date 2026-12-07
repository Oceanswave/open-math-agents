import SemiBand150001x233x94w6
import SemiBand150001x233x100w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x233x94w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 753≤q) (hi : q<857) : SquareGoal (233*q) := by
  by_cases h : q<801
  · exact semi150001x233x94w6 qp qm lt mod lo h
  · exact semi150001x233x100w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
