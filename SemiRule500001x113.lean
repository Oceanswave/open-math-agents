import SemiBand500001x113x553
import SemiBand500001x113x809
import SemiBand500001x113x1065
import SemiBand500001x113x1321
import SemiBand500001x113x1577
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x113 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 500001≤113*q) (hi : 113*q<1520417) : SquareGoal (113*q) := by
  by_cases h553 : q<6473
  · exact semi500001x113x553 qp qm lt mod (by omega) h553
  by_cases h809 : q<8521
  · exact semi500001x113x809 qp qm lt mod (by omega) h809
  by_cases h1065 : q<10569
  · exact semi500001x113x1065 qp qm lt mod (by omega) h1065
  by_cases h1321 : q<12617
  · exact semi500001x113x1321 qp qm lt mod (by omega) h1321
  exact semi500001x113x1577 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
