import SemiBand150001x89x227w8
import SemiBand150001x89x235w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x89x227w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 1817≤q) (hi : q<1945) : SquareGoal (89*q) := by
  by_cases h : q<1881
  · exact semi150001x89x227w8 qp qm lt mod lo h
  · exact semi150001x89x235w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
