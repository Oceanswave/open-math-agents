import SemiBand500001x137x457
import SemiBand500001x137x713
import SemiBand500001x137x969
import SemiBand500001x137x1225
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semiRule500001x137 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 500001≤137*q) (hi : 137*q<1520417) : SquareGoal (137*q) := by
  by_cases h457 : q<5705
  · exact semi500001x137x457 qp qm lt mod (by omega) h457
  by_cases h713 : q<7753
  · exact semi500001x137x713 qp qm lt mod (by omega) h713
  by_cases h969 : q<9801
  · exact semi500001x137x969 qp qm lt mod (by omega) h969
  exact semi500001x137x1225 qp qm lt mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
