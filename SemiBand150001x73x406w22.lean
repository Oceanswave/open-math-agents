import SemiBand150001x73x406w11
import SemiBand150001x73x417w11
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x406w22 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3249≤q) (hi : q<3425) : SquareGoal (73*q) := by
  by_cases h : q<3337
  · exact semi150001x73x406w11 qp qm lt mod lo h
  · exact semi150001x73x417w11 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
