import SemiBand150001x73x417w5
import SemiBand150001x73x422w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x417w11 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3337≤q) (hi : q<3425) : SquareGoal (73*q) := by
  by_cases h : q<3377
  · exact semi150001x73x417w5 qp qm lt mod lo h
  · exact semi150001x73x422w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
