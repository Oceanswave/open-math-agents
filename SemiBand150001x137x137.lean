import SemiBand150001x137x137w32
import SemiBand150001x137x169w32
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x137x137 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1097≤q) (hi : q<1609) : SquareGoal (137*q) := by
  by_cases h : q<1353
  · exact semi150001x137x137w32 qp qm lt mod lo h
  · exact semi150001x137x169w32 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
