import SemiBand150001x113x265w6
import SemiBand150001x113x271w6
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x113x265w12 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 2121≤q) (hi : q<2217) : SquareGoal (113*q) := by
  by_cases h : q<2169
  · exact semi150001x113x265w6 qp qm lt mod lo h
  · exact semi150001x113x271w6 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
