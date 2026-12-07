import SemiBand150001x41x586w32
import SemiBand150001x41x618w32
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x41x586 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 4689≤q) (hi : q<5201) : SquareGoal (41*q) := by
  by_cases h : q<4945
  · exact semi150001x41x586w32 qp qm lt mod lo h
  · exact semi150001x41x618w32 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
