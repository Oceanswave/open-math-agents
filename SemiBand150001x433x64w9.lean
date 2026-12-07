import SemiBand150001x433x64w4
import SemiBand150001x433x68w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x433x64w9 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 433<q) (mod : (433*q)%16=1) (lo : 513≤q) (hi : q<585) : SquareGoal (433*q) := by
  by_cases h : q<545
  · exact semi150001x433x64w4 qp qm lt mod lo h
  · exact semi150001x433x68w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
