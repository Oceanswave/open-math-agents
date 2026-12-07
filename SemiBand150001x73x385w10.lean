import SemiBand150001x73x385w5
import SemiBand150001x73x390w5
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x385w10 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3081≤q) (hi : q<3161) : SquareGoal (73*q) := by
  by_cases h : q<3121
  · exact semi150001x73x385w5 qp qm lt mod lo h
  · exact semi150001x73x390w5 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
