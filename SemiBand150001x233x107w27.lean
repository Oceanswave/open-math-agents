import SemiBand150001x233x107w13
import SemiBand150001x233x120w14
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x233x107w27 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 857≤q) (hi : q<1073) : SquareGoal (233*q) := by
  by_cases h : q<961
  · exact semi150001x233x107w13 qp qm lt mod lo h
  · exact semi150001x233x120w14 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
