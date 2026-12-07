import SemiBand150001x281x89w5
import SemiBand150001x281x94w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x281x89w11 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 713≤q) (hi : q<801) : SquareGoal (281*q) := by
  by_cases h : q<753
  · exact semi150001x281x89w5 qp qm lt mod lo h
  · exact semi150001x281x94w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
