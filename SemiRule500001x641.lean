import SemiBand500001x641x98
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x641 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 641<q) (mod : (641*q)%16=1) (lo : 500001≤641*q) (hi : 641*q<1520417) : SquareGoal (641*q) := by
  exact semi500001x641x98 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
