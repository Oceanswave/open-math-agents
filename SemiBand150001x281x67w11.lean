import SemiBand150001x281x67w5
import SemiBand150001x281x72w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x281x67w11 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 537≤q) (hi : q<625) : SquareGoal (281*q) := by
  by_cases h : q<577
  · exact semi150001x281x67w5 qp qm lt mod lo h
  · exact semi150001x281x72w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
