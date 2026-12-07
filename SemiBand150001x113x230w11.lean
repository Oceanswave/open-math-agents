import SemiBand150001x113x230w5
import SemiBand150001x113x235w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x113x230w11 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 1841≤q) (hi : q<1929) : SquareGoal (113*q) := by
  by_cases h : q<1881
  · exact semi150001x113x230w5 qp qm lt mod lo h
  · exact semi150001x113x235w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
