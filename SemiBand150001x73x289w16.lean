import SemiBand150001x73x289w8
import SemiBand150001x73x297w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x289w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 2313≤q) (hi : q<2441) : SquareGoal (73*q) := by
  by_cases h : q<2377
  · exact semi150001x73x289w8 qp qm lt mod lo h
  · exact semi150001x73x297w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
