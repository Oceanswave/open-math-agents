import SemiBand150001x73x385w21
import SemiBand150001x73x406w22
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x385 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3081≤q) (hi : q<3425) : SquareGoal (73*q) := by
  by_cases h : q<3249
  · exact semi150001x73x385w21 qp qm lt mod lo h
  · exact semi150001x73x406w22 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
