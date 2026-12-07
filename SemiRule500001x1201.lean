import SemiBand500001x1201x151
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x1201 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1201<q) (mod : (1201*q)%16=1) (lo : 500001≤1201*q) (hi : 1201*q<1520417) : SquareGoal (1201*q) := by
  exact semi500001x1201x151 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
