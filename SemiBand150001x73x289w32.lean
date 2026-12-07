import SemiBand150001x73x289w16
import SemiBand150001x73x305w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x289w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 2313≤q) (hi : q<2569) : SquareGoal (73*q) := by
  by_cases h : q<2441
  · exact semi150001x73x289w16 qp qm lt mod lo h
  · exact semi150001x73x305w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
