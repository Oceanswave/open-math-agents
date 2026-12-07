import SemiBand150001x433x55w9
import SemiBand150001x433x64w9
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x433x55 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 433<q) (mod : (433*q)%16=1) (lo : 441≤q) (hi : q<585) : SquareGoal (433*q) := by
  by_cases h : q<513
  · exact semi150001x433x55w9 qp qm lt mod lo h
  · exact semi150001x433x64w9 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
