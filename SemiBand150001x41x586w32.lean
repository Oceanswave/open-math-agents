import SemiBand150001x41x586w16
import SemiBand150001x41x602w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x586w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 4689≤q) (hi : q<4945) : SquareGoal (41*q) := by
  by_cases h : q<4817
  · exact semi150001x41x586w16 qp qm lt mod lo h
  · exact semi150001x41x602w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
