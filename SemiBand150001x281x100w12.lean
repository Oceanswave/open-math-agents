import SemiBand150001x281x100w6
import SemiBand150001x281x106w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x281x100w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 801≤q) (hi : q<897) : SquareGoal (281*q) := by
  by_cases h : q<849
  · exact semi150001x281x100w6 qp qm lt mod lo h
  · exact semi150001x281x106w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
