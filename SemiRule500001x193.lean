import SemiBand500001x193x324
import SemiBand500001x193x580
import SemiBand500001x193x836
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x193 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 500001≤193*q) (hi : 193*q<1520417) : SquareGoal (193*q) := by
  by_cases h324 : q<4641
  · exact semi500001x193x324 qp qm lt mod (by omega) h324
  by_cases h580 : q<6689
  · exact semi500001x193x580 qp qm lt mod (by omega) h580
  exact semi500001x193x836 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
