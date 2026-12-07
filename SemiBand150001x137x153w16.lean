import SemiBand150001x137x153w8
import SemiBand150001x137x161w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x137x153w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1225≤q) (hi : q<1353) : SquareGoal (137*q) := by
  by_cases h : q<1289
  · exact semi150001x137x153w8 qp qm lt mod lo h
  · exact semi150001x137x161w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
