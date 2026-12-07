import SemiBand150001x449x57
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x449 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 449<q) (mod : (449*q)%16=1) (lo : 150001≤449*q) (hi : 449*q<250001) : SquareGoal (449*q) := by
  exact semi150001x449x57 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
