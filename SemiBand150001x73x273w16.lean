import SemiBand150001x73x273w8
import SemiBand150001x73x281w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x73x273w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 2185≤q) (hi : q<2313) : SquareGoal (73*q) := by
  by_cases h : q<2249
  · exact semi150001x73x273w8 qp qm lt mod lo h
  · exact semi150001x73x281w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
