import SemiBand150001x137x137
import SemiBand150001x137x201
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x137 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 150001≤137*q) (hi : 137*q<250001) : SquareGoal (137*q) := by
  by_cases h137 : q<1609
  · exact semi150001x137x137 qp qm lt mod (by clear mod;omega) h137
  exact semi150001x137x201 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
