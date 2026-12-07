import SemiBand150001x281x67w11
import SemiBand150001x281x78w11
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x281x67w22 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 537≤q) (hi : q<713) : SquareGoal (281*q) := by
  by_cases h : q<625
  · exact semi150001x281x67w11 qp qm lt mod lo h
  · exact semi150001x281x78w11 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
