import SemiBand150001x89x211w16
import SemiBand150001x89x227w16
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x89x211w32 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 1689≤q) (hi : q<1945) : SquareGoal (89*q) := by
  by_cases h : q<1817
  · exact semi150001x89x211w16 qp qm lt mod lo h
  · exact semi150001x89x227w16 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
