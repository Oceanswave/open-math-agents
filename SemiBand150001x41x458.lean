import SemiBand150001x41x458w32
import SemiBand150001x41x490w32
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x458 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 3665≤q) (hi : q<4177) : SquareGoal (41*q) := by
  by_cases h : q<3921
  · exact semi150001x41x458w32 qp qm lt mod lo h
  · exact semi150001x41x490w32 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
