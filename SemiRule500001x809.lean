import SemiBand500001x809x102
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x809 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 809<q) (mod : (809*q)%16=1) (lo : 500001≤809*q) (hi : 809*q<1520417) : SquareGoal (809*q) := by
  exact semi500001x809x102 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
