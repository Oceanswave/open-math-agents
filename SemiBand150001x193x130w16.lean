import SemiBand150001x193x130w8
import SemiBand150001x193x138w8
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x193x130w16 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 1041≤q) (hi : q<1169) : SquareGoal (193*q) := by
  by_cases h : q<1105
  · exact semi150001x193x130w8 qp qm lt mod lo h
  · exact semi150001x193x138w8 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
