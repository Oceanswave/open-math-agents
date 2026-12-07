import SemiBand150001x257x73w24
import SemiBand150001x257x97w25
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x257x73 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 585≤q) (hi : q<977) : SquareGoal (257*q) := by
  by_cases h : q<777
  · exact semi150001x257x73w24 qp qm lt mod lo h
  · exact semi150001x257x97w25 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
