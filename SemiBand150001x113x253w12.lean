import SemiBand150001x113x253w6
import SemiBand150001x113x259w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x113x253w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 2025≤q) (hi : q<2121) : SquareGoal (113*q) := by
  by_cases h : q<2073
  · exact semi150001x113x253w6 qp qm lt mod lo h
  · exact semi150001x113x259w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
