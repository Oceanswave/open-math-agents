import SemiBand150001x257x109w6
import SemiBand150001x257x115w7
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x257x109w13 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 873≤q) (hi : q<977) : SquareGoal (257*q) := by
  by_cases h : q<921
  · exact semi150001x257x109w6 qp qm lt mod lo h
  · exact semi150001x257x115w7 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
