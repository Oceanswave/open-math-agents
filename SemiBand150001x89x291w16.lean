import SemiBand150001x89x291w8
import SemiBand150001x89x299w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x89x291w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 2329≤q) (hi : q<2457) : SquareGoal (89*q) := by
  by_cases h : q<2393
  · exact semi150001x89x291w8 qp qm lt mod lo h
  · exact semi150001x89x299w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
