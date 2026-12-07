import SemiBand150001x113x241w6
import SemiBand150001x113x247w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x113x241w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 1929≤q) (hi : q<2025) : SquareGoal (113*q) := by
  by_cases h : q<1977
  · exact semi150001x113x241w6 qp qm lt mod lo h
  · exact semi150001x113x247w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
