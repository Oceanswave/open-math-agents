import SemiBand150001x233x107w6
import SemiBand150001x233x113w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x233x107w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 857≤q) (hi : q<961) : SquareGoal (233*q) := by
  by_cases h : q<905
  · exact semi150001x233x107w6 qp qm lt mod lo h
  · exact semi150001x233x113w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
