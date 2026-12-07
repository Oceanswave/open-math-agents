import SemiBand150001x17x1503w8
import SemiBand150001x17x1511w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x17x1503w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 12025≤q) (hi : q<12153) : SquareGoal (17*q) := by
  by_cases h : q<12089
  · exact semi150001x17x1503w8 qp qm lt mod lo h
  · exact semi150001x17x1511w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
