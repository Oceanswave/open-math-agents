import SemiBand150001x257x97w12
import SemiBand150001x257x109w13
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x257x97w25 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 777≤q) (hi : q<977) : SquareGoal (257*q) := by
  by_cases h : q<873
  · exact semi150001x257x97w12 qp qm lt mod lo h
  · exact semi150001x257x109w13 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
